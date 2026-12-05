use fcmp_linear_scan as allocator;
use fcmp_regalloc_checker as checker;
pub fn certified_view(p: allocator::Plan) -> checker::Plan {
    fn copies(edits: Vec<allocator::Copy>) -> Vec<checker::Copy> {
        edits
            .into_iter()
            .map(|m| checker::Copy {
                from: m.from,
                to: m.to,
                ty: m.ty,
            })
            .collect()
    }
    checker::Plan {
        slots: p
            .slots
            .into_iter()
            .map(|s| checker::Slot {
                offset: s.offset,
                size: s.size,
            })
            .collect(),
        prologue: copies(p.prologue),
        zero_locals: p.zero_locals,
        blocks: p
            .blocks
            .into_iter()
            .map(|b| checker::Block {
                parameters: b.parameters,
                selector: b.selector,
                exit_moves: copies(b.exit_moves),
                edges: b.edges.into_iter().map(copies).collect(),
                steps: b
                    .steps
                    .into_iter()
                    .map(|s| checker::Step {
                        before: copies(s.before),
                        operands: s.operands,
                        after: copies(s.after),
                    })
                    .collect(),
            })
            .collect(),
    }
}
