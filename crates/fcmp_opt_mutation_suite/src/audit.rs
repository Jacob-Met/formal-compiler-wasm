use crate::{
    catalog::{catalog, Kind, Mutant},
    symbolic,
};
use fcmp_abi::{CompileError, ExecutionOutcome, SplitMix64, TrapReason, ValType, WasmVal};
use fcmp_cfg_lifter::Opcode;
use fcmp_instr_scalar::{Global, Immediate, Instruction};
use fcmp_opt_pipeline::{verify_graph, Compiler, Context, Executable, Linker, OptLevel};
use fcmp_shadow_vm::{Limits, Module, Vm};
type Result<T> = std::result::Result<T, CompileError>;
fn bad(s: impl Into<String>) -> CompileError {
    CompileError::TranslationValidationFailure(s.into())
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Observation {
    pub outcome: ExecutionOutcome,
    pub memory_fnv: Option<u64>,
}
#[derive(Clone, Debug)]
pub struct Witness {
    pub arguments: Vec<WasmVal>,
    pub fuel: u64,
    pub reference: Observation,
    /// None for a bounds-certificate rejection: no unchecked execution occurs.
    pub mutated: Option<Observation>,
}
#[derive(Clone, Debug)]
pub struct Finding {
    pub id: usize,
    pub name: String,
    pub differential: Witness,
    pub symbolic: Witness,
    pub decision_nodes: usize,
    pub symbolic_variables: usize,
    pub bit_vector_circuit: bool,
    pub tested_observations: usize,
    pub bounds_certificate_rejected: bool,
}
#[derive(Clone, Debug, Default)]
pub struct AuditReport {
    pub findings: Vec<Finding>,
    pub native_rewrite_kills: usize,
    pub rejected_bounds_claims: usize,
    pub clean_observations: usize,
    pub stage_observations: usize,
}
fn shadow(bytes: &[u8], args: &[WasmVal], fuel: u64, memory: bool) -> Result<Observation> {
    let module = Module::compile(bytes)?;
    let mut vm = Vm::new(Limits::default());
    let init = vm.instantiate("case", module, 10_000)?;
    if !matches!(init, ExecutionOutcome::Values { .. }) {
        return Err(bad("ordinary module initialization trapped"));
    }
    let outcome = vm.invoke("case", "run", args, fuel)?;
    let memory_fnv = if memory {
        Some(vm.memory_digest("case", "memory")?)
    } else {
        None
    };
    Ok(Observation {
        outcome,
        memory_fnv,
    })
}
fn execute(exe: &Executable<'_>, args: &[WasmVal], fuel: u64) -> Result<Observation> {
    let (s, init) = exe.instantiate(Linker::default(), 10_000)?;
    if !matches!(init, ExecutionOutcome::Values { .. }) {
        return Err(bad("optimized initialization trapped"));
    }
    let mut state = s.ok_or_else(|| bad("missing optimized state"))?;
    let outcome = exe.invoke(&mut state, 0, args, fuel)?;
    let memory_fnv = state.memory.as_ref().map(|m| m.fnv1a64());
    Ok(Observation {
        outcome,
        memory_fnv,
    })
}
fn verify(exe: &mut Executable<'_>, context: &Context) -> Result<()> {
    let mut c = context.clone();
    c.globals.push(Global {
        value: ValType::I64,
        mutable: true,
    });
    c.globals.push(Global {
        value: ValType::I32,
        mutable: true,
    });
    for f in exe.functions_mut() {
        verify_graph(f, &c)?
    }
    Ok(())
}
fn expanded_mutation(exe: &mut Executable<'_>, spec: &Mutant) -> Result<()> {
    let wide = spec.ty == ValType::I64;
    let source = if spec.kind == Kind::UnmaskedShift {
        if wide {
            0x86
        } else {
            0x74
        }
    } else if wide {
        0x7f
    } else {
        0x6d
    };
    let mut changes = 0;
    for function in exe.functions_mut() {
        for block in &mut function.blocks {
            let Some(at) = block.steps.iter().position(|s| {
                matches!(&s.op,
                Some(op) if matches!(&op.opcode,Opcode::Scalar(i) if i.opcode==source))
            }) else {
                continue;
            };
            let template = block.steps[at].clone();
            let original = template
                .op
                .as_ref()
                .ok_or_else(|| bad("missing operation"))?;
            if original.inputs.len() != 2 || original.outputs.len() != 1 {
                return Err(bad("binary mutation arity"));
            }
            let a = original.inputs[0];
            let b = original.inputs[1];
            let out = original.outputs[0];
            let n = function.value_types.len();
            let make = |opcode, immediate, inputs: Vec<usize>, output| {
                let mut step = template.clone();
                step.op = Some(fcmp_cfg_lifter::Operation {
                    opcode: Opcode::Scalar(Instruction {
                        opcode,
                        subopcode: None,
                        immediate,
                    }),
                    inputs,
                    outputs: vec![output],
                });
                step
            };
            let constant = |bits: u64, output| {
                make(
                    if wide { 0x42 } else { 0x41 },
                    if wide {
                        Immediate::Bits64(bits)
                    } else {
                        Immediate::Bits32(bits as u32)
                    },
                    vec![],
                    output,
                )
            };
            let replacement = if spec.kind == Kind::UnmaskedShift {
                function
                    .value_types
                    .extend([spec.ty, spec.ty, spec.ty, ValType::I32]);
                vec![
                    make(source, Immediate::None, vec![a, b], n),
                    constant(0, n + 1),
                    constant(if wide { 64 } else { 32 }, n + 2),
                    make(
                        if wide { 0x54 } else { 0x49 },
                        Immediate::None,
                        vec![b, n + 2],
                        n + 3,
                    ),
                    make(0x1b, Immediate::None, vec![n, n + 1, n + 3], out),
                ]
            } else {
                function.value_types.push(spec.ty);
                vec![
                    constant(1, n),
                    make(
                        if wide { 0x87 } else { 0x75 },
                        Immediate::None,
                        vec![a, n],
                        out,
                    ),
                ]
            };
            block.steps.splice(at..=at, replacement);
            changes += 1;
        }
    }
    if changes != 1 {
        return Err(bad(format!("expanded mutation changed {changes} sites")));
    }
    Ok(())
}

fn mutate(exe: &mut Executable<'_>, spec: &Mutant) -> Result<()> {
    if matches!(
        spec.kind,
        Kind::UnmaskedShift | Kind::PowerTwoDivisionAsShift
    ) {
        return expanded_mutation(exe, spec);
    }
    let mut changed = 0;
    let mut first_load = None;
    for function in exe.functions_mut() {
        for block in &mut function.blocks {
            for step in &mut block.steps {
                let Some(op) = step.op.as_mut() else { continue };
                let Opcode::Scalar(inst) = &mut op.opcode else {
                    continue;
                };
                match spec.kind {
                    Kind::Binary { from, to } if inst.opcode == from && changed == 0 => {
                        inst.opcode = to;
                        changed += 1;
                    }
                    Kind::SelfConstant { from, bits } if inst.opcode == from && changed == 0 => {
                        *inst = Instruction {
                            opcode: if spec.ty == ValType::F32 { 0x43 } else { 0x44 },
                            subopcode: None,
                            immediate: if spec.ty == ValType::F32 {
                                Immediate::Bits32(bits as u32)
                            } else {
                                Immediate::Bits64(bits)
                            },
                        };
                        op.inputs.clear();
                        changed += 1;
                    }
                    Kind::SelectSwap if inst.opcode == 0x1b && changed == 0 => {
                        if op.inputs.len() != 3 {
                            return Err(bad("select arity"));
                        }
                        op.inputs.swap(0, 1);
                        changed += 1;
                    }
                    Kind::DropDivisionTrap if inst.opcode == 0x6d && changed == 0 => {
                        inst.opcode = 0x6a;
                        changed += 1;
                    }
                    Kind::StaleForward if inst.opcode == 0x28 => {
                        if let Some(value) = first_load {
                            *inst = Instruction {
                                opcode: 0x72,
                                subopcode: None,
                                immediate: Immediate::None,
                            };
                            op.inputs = vec![value, value];
                            changed += 1;
                        } else {
                            first_load = op.outputs.first().copied()
                        }
                    }
                    Kind::DropFinalStore if inst.opcode == 0x36 && changed == 0 => {
                        step.op = None;
                        changed += 1;
                    }
                    Kind::WrongLoadExtension if inst.opcode == 0x2c && changed == 0 => {
                        inst.opcode = 0x2d;
                        changed += 1;
                    }
                    _ => {}
                }
            }
        }
    }
    if changed != 1 {
        return Err(bad(format!(
            "{} changed {changed} operations, expected one",
            spec.name
        )));
    }
    Ok(())
}
fn sample(spec: &Mutant, index: usize, rng: &mut SplitMix64) -> Vec<WasmVal> {
    const INTS: [u64; 16] = [
        0,
        1,
        u64::MAX,
        1 << 63,
        (1 << 63) - 1,
        2,
        u64::MAX - 1,
        31,
        32,
        33,
        63,
        64,
        65,
        127,
        128,
        255,
    ];
    const F32: [u32; 16] = [
        0, 0x80000000, 0x3f800000, 0xbf800000, 0x40000000, 0xc0000000, 0x3f000000, 0xbf000000,
        0x7f800000, 0xff800000, 0x7fc00000, 1, 0x80000001, 0x7f7fffff, 0x00800000, 0xff7fffff,
    ];
    const F64: [u64; 16] = [
        0,
        0x8000000000000000,
        0x3ff0000000000000,
        0xbff0000000000000,
        0x4000000000000000,
        0xc000000000000000,
        0x3fe0000000000000,
        0xbfe0000000000000,
        0x7ff0000000000000,
        0xfff0000000000000,
        0x7ff8000000000000,
        1,
        0x8000000000000001,
        0x7fefffffffffffff,
        0x0010000000000000,
        0xffefffffffffffff,
    ];
    (0..spec.signature().params.len())
        .map(|slot| {
            let k = (index + 5 * slot) % 16;
            let random = rng.next_u64();
            match spec.ty {
                ValType::I32 => WasmVal::I32(if index < 16 {
                    let v = INTS[k];
                    if v == 1 << 63 {
                        1 << 31
                    } else if v == (1 << 63) - 1 {
                        (1 << 31) - 1
                    } else {
                        v as u32
                    }
                } else {
                    random as u32
                }),
                ValType::I64 => WasmVal::I64(if index < 16 { INTS[k] } else { random }),
                ValType::F32 => WasmVal::F32Bits(if index < 16 { F32[k] } else { random as u32 }),
                ValType::F64 => WasmVal::F64Bits(if index < 16 { F64[k] } else { random }),
                _ => unreachable!(),
            }
        })
        .collect()
}
fn ensure_equal(spec: &Mutant, expected: &Observation, actual: &Observation) -> Result<()> {
    if expected == actual {
        Ok(())
    } else {
        Err(bad(format!(
            "clean compiler mismatch in {}: {expected:?} vs {actual:?}",
            spec.name
        )))
    }
}
fn verify_native_memory_stages(
    bytes: &[u8],
    spec: &Mutant,
    args: &[WasmVal],
    fuel: u64,
    expected: &Observation,
) -> Result<usize> {
    let (forwarded, _) = fcmp_load_forwarding::compile(bytes)?;
    let (state, _) = forwarded.instantiate(10_000)?;
    let mut state = state.ok_or_else(|| bad("forwarder instance"))?;
    let outcome = forwarded.invoke(&mut state, 0, args, fuel)?;
    ensure_equal(
        spec,
        expected,
        &Observation {
            outcome,
            memory_fnv: state.memory.as_ref().map(|m| m.fnv1a64()),
        },
    )?;
    let mut dse = fcmp_dse::compile(bytes)?;
    let (state, _) = dse.instantiate(10_000)?;
    let mut state = state.ok_or_else(|| bad("DSE instance"))?;
    let outcome = dse.invoke(&mut state, 0, args, fuel)?;
    ensure_equal(
        spec,
        expected,
        &Observation {
            outcome,
            memory_fnv: state.memory.as_ref().map(|m| m.fnv1a64()),
        },
    )?;
    let bce = fcmp_bce::compile(bytes)?;
    let (state, _) = bce.instantiate(10_000)?;
    let mut state = state.ok_or_else(|| bad("bounds instance"))?;
    let outcome = bce.invoke(&mut state, 0, args, fuel)?;
    ensure_equal(
        spec,
        expected,
        &Observation {
            outcome,
            memory_fnv: state.memory_digest(),
        },
    )?;
    Ok(3)
}
fn bounds_finding(
    spec: &Mutant,
    bytes: &[u8],
    args: Vec<WasmVal>,
    nodes: usize,
    variables: usize,
) -> Result<Finding> {
    let compiled = fcmp_bce::compile(bytes)?;
    let access = compiled
        .accesses()
        .next()
        .ok_or_else(|| bad("missing bounds proof site"))?;
    // The proposed certificate uses a deliberately narrowed end calculation.
    // The live checker sees the original wide-address proof obligation.
    let wrapped = access
        .maximum_base
        .wrapping_add(access.offset)
        .wrapping_add(access.width as u32);
    let wide = u64::from(access.maximum_base) + u64::from(access.offset) + u64::from(access.width);
    if !(wrapped <= 65536 && wide > 65536) {
        return Err(bad("bounds mutation was not activated"));
    }
    if compiled.accepts(access.site, fcmp_bce::Proof::DeclaredMinimum) {
        return Err(bad("invalid narrowed bounds claim was accepted"));
    }
    let observed = shadow(bytes, &args, 512, true)?;
    if !matches!(
        observed.outcome,
        ExecutionOutcome::Trapped {
            reason: TrapReason::OutOfBoundsMemoryAccess,
            ..
        }
    ) {
        return Err(bad(format!(
            "model did not witness wide-address failure: {observed:?}"
        )));
    }
    let symbolic = Witness {
        arguments: args,
        fuel: 512,
        reference: observed,
        mutated: None,
    };
    let mut differential = None;
    let mut tested = 0;
    for base in [0, 1, 65524, 65525, u32::MAX, u32::MAX - 1, u32::MAX - 7] {
        let exact = u64::from(base) + u64::from(access.offset) + u64::from(access.width);
        let narrowed = base
            .wrapping_add(access.offset)
            .wrapping_add(access.width as u32);
        tested += 1;
        if exact > 65536 && narrowed <= 65536 && differential.is_none() {
            let args = vec![WasmVal::I32(base)];
            let observed = shadow(bytes, &args, 512, true)?;
            if !matches!(
                observed.outcome,
                ExecutionOutcome::Trapped {
                    reason: TrapReason::OutOfBoundsMemoryAccess,
                    ..
                }
            ) {
                return Err(bad("differential address model failed checked replay"));
            }
            differential = Some(Witness {
                arguments: args,
                fuel: 512,
                reference: observed,
                mutated: None,
            });
        }
    }
    let differential = differential.ok_or_else(|| bad("no independent bounds witness"))?;
    Ok(Finding {
        id: spec.id,
        name: spec.name.clone(),
        differential,
        symbolic,
        decision_nodes: nodes,
        symbolic_variables: variables,
        bit_vector_circuit: true,
        tested_observations: tested,
        bounds_certificate_rejected: true,
    })
}
/// Return real counterexamples for the fixed mutation catalog. The final
/// bounds case is rejected as a proposed proof, without unchecked memory
/// execution. random_cases>=16 guarantees the common arithmetic/IEEE edges
/// are exercised, but no expected outcome is embedded in a fixture.
pub fn audit(seed: u64, random_cases: usize) -> Result<AuditReport> {
    if !(16..=1024).contains(&random_cases) {
        return Err(bad("case budget must be 16..=1024"));
    }
    let mut report = AuditReport::default();
    for spec in catalog() {
        let bytes = spec.module();
        let context = spec.context();
        let model = symbolic::search(&spec).ok_or_else(|| {
            bad(format!(
                "bounded symbolic search found no model: {}",
                spec.name
            ))
        })?;
        if spec.kind == Kind::WrappedBoundsClaim {
            report.findings.push(bounds_finding(
                &spec,
                &bytes,
                model.arguments,
                model.decision_nodes,
                model.variables,
            )?);
            report.rejected_bounds_claims += 1;
            continue;
        }
        let clean_compiler = Compiler::compile(&bytes, &[context.clone()], OptLevel::O2)?;
        let (clean, _) = clean_compiler.executable()?;
        let mutant_compiler = Compiler::compile(&bytes, &[context.clone()], OptLevel::O0)?;
        let (mut altered, _) = mutant_compiler.executable()?;
        mutate(&mut altered, &spec)?;
        verify(&mut altered, &context)?;
        let expected = shadow(&bytes, &model.arguments, 512, spec.memory())?;
        ensure_equal(&spec, &expected, &execute(&clean, &model.arguments, 512)?)?;
        let changed = execute(&altered, &model.arguments, 512)?;
        if expected == changed {
            return Err(bad(format!(
                "symbolic model did not replay for {}",
                spec.name
            )));
        }
        let symbolic = Witness {
            arguments: model.arguments.clone(),
            fuel: 512,
            reference: expected.clone(),
            mutated: Some(changed),
        };
        report.clean_observations += 1;
        if spec.memory() {
            report.stage_observations +=
                verify_native_memory_stages(&bytes, &spec, &model.arguments, 512, &expected)?
        }
        let mut rng = SplitMix64::new(seed ^ (spec.id as u64).wrapping_mul(0x9e3779b97f4a7c15));
        let mut differential = None;
        let mut tested = 0;
        for index in 0..random_cases {
            let args = sample(&spec, index, &mut rng);
            for fuel in [0, 1, 2, 4, 8, 16, 32, 512] {
                let expected = shadow(&bytes, &args, fuel, spec.memory())?;
                ensure_equal(&spec, &expected, &execute(&clean, &args, fuel)?)?;
                let changed = execute(&altered, &args, fuel)?;
                if expected != changed && differential.is_none() {
                    differential = Some(Witness {
                        arguments: args.clone(),
                        fuel,
                        reference: expected,
                        mutated: Some(changed),
                    });
                }
                tested += 1;
                report.clean_observations += 1;
            }
        }
        let differential =
            differential.ok_or_else(|| bad(format!("differential search missed {}", spec.name)))?;
        report.findings.push(Finding {
            id: spec.id,
            name: spec.name,
            differential,
            symbolic,
            decision_nodes: model.decision_nodes,
            symbolic_variables: model.variables,
            bit_vector_circuit: model.circuit,
            tested_observations: tested,
            bounds_certificate_rejected: false,
        });
        report.native_rewrite_kills += 1;
    }
    Ok(report)
}
