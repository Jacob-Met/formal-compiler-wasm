"""Bounded test model for LLVM-disassembled AArch64 objects, not a hardware timer."""
import math
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path


def tool(name):
    for candidate in (name, *(f"{name}-{v}" for v in range(22, 15, -1))):
        if shutil.which(candidate):
            return candidate
    raise RuntimeError(f"{name} is required for cross-object verification")


def disassemble(source, tmp):
    obj = tmp / "function.o"
    subprocess.run([tool("llvm-mc"), "-triple=aarch64", "-filetype=obj",
                    "-o", obj, source], check=True)
    listing = subprocess.check_output([tool("llvm-objdump"), "-d",
                                       "--no-show-raw-insn", obj], text=True)
    result = []
    for line in listing.splitlines():
        match = re.match(r"\s*([0-9a-f]+):\s+(\w+(?:\.\w+)?)\s*(.*)", line)
        if match:
            assert int(match[1], 16) == 4 * len(result)
            operands = match[3].split("//")[0].split("<")[0].strip().lower()
            result.append((match[2], re.findall(r"\[[xw]\d+(?:, [^\]]+)?\]|\{[^}]+\}|[^, ]+", operands)))
    assert result
    return result


WIDTH = {"b": 8, "h": 16, "s": 32, "d": 64}
MASK = (1 << 128) - 1


def lanes(bits, width, signed=False):
    mask = (1 << width) - 1
    result = [(bits >> i) & mask for i in range(0, 128, width)]
    return [x - (1 << width) if signed and x >> (width-1) else x for x in result]


def pack(items, width):
    return sum((x & ((1 << width) - 1)) << (i * width) for i, x in enumerate(items))


def floating(bits, width):
    return struct.unpack("<f" if width == 32 else "<d", bits.to_bytes(width//8, "little"))[0]


def simd(op, args, get):
    d, a, *rest = args
    if op == "tbl":
        table = b"".join(get(r).to_bytes(16, "little") for r in re.findall(r"v\d+", a))
        return pack([table[i] if i < len(table) else 0 for i in lanes(get(rest[0]), 8)], 8)
    x = get(a)
    y = get(rest[0]) if rest else 0
    if op == "bsl":
        mask = get(d)
        return (mask & x) | (~mask & y)
    if op in ("mvn", "not"): return ~x
    if op == "and": return x & y
    if op == "bic": return x & ~y
    if op == "orr": return x | y
    if op == "eor": return x ^ y
    width = WIDTH[d[-1]]
    if op == "dup": return pack([x] * (128//width), width)
    signed = op.startswith("s")
    if op in ("saddlp", "uaddlp"):
        v = lanes(x, width//2, signed)
        return pack([a+b for a,b in zip(v[::2], v[1::2])], width)
    if op.startswith(("smull", "umull")):
        first = 128//width if op.endswith("2") else 0
        a, b = lanes(x, width//2, signed), lanes(y, width//2, signed)
        return pack([a[i]*b[i] for i in range(first,first+128//width)], width)
    lo, hi = (-(1 << (width-1)), (1 << (width-1))-1) if signed else (0, (1 << width)-1)
    out = []
    for a, b in zip(lanes(x, width, signed), lanes(y, width, signed)):
        if op == "sqrdmulh":
            v = (2*a*b + (1 << (width-1))) >> width
            v = max(lo,min(v,hi))
        elif op in ("add", "sub", "uqadd", "sqadd", "uqsub", "sqsub"):
            v = a+b if op.endswith("add") else a-b
            if op[1] == "q": v = max(lo,min(v,hi))
        elif op in ("fcmeq", "fmin", "fmax"):
            fa, fb = floating(a,width), floating(b,width)
            if op == "fcmeq": v = -int(fa == fb)
            elif math.isnan(fa) or math.isnan(fb):
                # Arm may propagate operand payloads; canonicalization must occur in code.
                v = (a if math.isnan(fa) else b) | (1 << (22 if width==32 else 51))
            elif fa == fb: v = (a|b) if op=="fmin" else (a&b)
            elif op == "fmin": v = a if fa<fb else b
            else: v = a if fa>fb else b
        else:
            raise ValueError(op)
        out.append(v)
    return pack(out, width)


def execute(code, frame, memory, fuel, count):
    # Isolate buffers and fail on every access spanning a buffer boundary.
    buffers = {1<<36:bytearray(frame),2<<36:bytearray(memory),
               3<<36:bytearray(fuel.to_bytes(8,"little")),4<<36:bytearray(16*count)}
    reg = dict(x0=1<<36, x1=2<<36, x2=len(memory), x3=3<<36, x4=4<<36,
               fpcr=0x400000, fpsr=0x8000000)
    def key(r):
        if r[0] == "w": return "x"+r[1:]
        if r[0] in "vdq": return "v"+re.match(r".(\d+)",r)[1]
        return r
    def get(r):
        if r=="xzr": return 0
        if r.startswith("#"): return int(r[1:],0)
        bits = reg[key(r)]
        if r.endswith(".s[0]") or r.startswith("w"): return bits & 0xffffffff
        return bits
    def put(r, val):
        if r.endswith(".d[1]"):
            val = (get(r) & ((1<<64)-1)) | (val<<64)
        limit = 32 if r.startswith("w") else 128 if r.startswith(("q","v")) else 64
        reg[key(r)] = val & ((1<<limit)-1)
    pc = 0
    for _ in range(10000):
        op, args = code[pc]
        pc += 1
        if op == "ret":
            assert reg["fpcr"]==0x400000 and reg["fpsr"]==0x8000000
            return get("w0"), int.from_bytes(buffers[3<<36],"little"), buffers[4<<36], buffers[2<<36]
        if op == "isb": continue
        if op in ("ldr","str"):
            dst, addr = args
            fields = addr.strip("[]").split(", ")
            addr = sum(get(x) for x in fields)
            size = 16 if dst.startswith("q") else 8
            base = (addr>>36)<<36
            buf = buffers[base]
            idx = addr-base
            assert idx+size <= len(buf), "target accessed outside ABI buffer"
            if op=="ldr": put(dst, int.from_bytes(buf[idx:idx+size],"little"))
            else: buf[idx:idx+size] = get(dst).to_bytes(size,"little")
        elif op in ("mov","fmov","mrs","msr"):
            put(args[0],get(args[1]))
        elif op == "movk":
            dst, imm, _, shift = args
            n = get(shift)
            put(dst, (get(dst) & ~(0xffff<<n)) | get(imm)<<n)
        elif op in ("add","sub") and args[0].startswith("x"):
            a, b = map(get,args[1:])
            put(args[0], a+b if op=="add" else a-b)
        elif op == "cmp":
            a, b = map(get,args)
            cmp = (a>b)-(a<b)
        elif op in ("b","b.lo","b.hi","b.eq","cbnz","cbz"):
            if (op=="b" or op=="b.lo" and cmp<0 or op=="b.hi" and cmp>0
                or op=="b.eq" and cmp==0 or op=="cbnz" and get(args[0])!=0
                or op=="cbz" and get(args[0])==0):
                pc = int(args[-1],0)//4
        else:
            put(args[0],simd(op,args,get)&MASK)
    raise RuntimeError("instruction budget")


def linux_fixture(source, cases, tmp):
    """Link a libc-free AArch64 Linux invocation of the same frame ABI."""
    asm = [Path(source).read_text(), ".text", ".global _start", "_start:"]
    data = [".data"]
    for i, (frame, memory, fuel, count) in enumerate(cases):
        def label(name):
            return f".Lfixture_{name}_{i}"
        def byte_data(raw):
            return ".byte " + ",".join(str(b) for b in raw)
        # Write the status/fuel/result/memory observation in one short syscall.
        asm.extend([f"ldr x0, ={label('frame')}", f"ldr x1, ={label('memory')}",
                    f"mov x2, #{len(memory)}", f"ldr x3, ={label('fuel')}",
                    f"ldr x4, ={label('result')}", "bl fcmp_neon_0",
                    f"ldr x1, ={label('status')}", "str w0, [x1]",
                    "mov x0, #1", f"mov x2, #{16 + 16*count + len(memory)}",
                    "mov x8, #64", "svc #0"])
        data.extend([".balign 16", label("frame")+":", byte_data(frame),".balign 16",
                     label("status")+":", ".quad 0", label("fuel")+":", f".quad {fuel}",
                     label("result")+":", f".zero {16*count}", label("memory")+":", byte_data(memory)])
    asm.extend(["mov x0, #0","mov x8, #93","svc #0",".ltorg"])
    src, obj, elf = (tmp / n for n in ("fixture.s","fixture.o","fixture.elf"))
    src.write_text(chr(10).join(asm+data)+chr(10))
    subprocess.run([tool("llvm-mc"), "-triple=aarch64", "-filetype=obj",
                    "-o",obj,src],check=True)
    subprocess.run([tool("ld.lld"),"-m","aarch64elf","-static","-e","_start",
                    "-o",elf,obj],check=True)
    return elf


with tempfile.TemporaryDirectory() as work:
    tmp = Path(work)
    program = disassemble(sys.argv[1],tmp)
    cases = []
    for line in sys.stdin:
        frame, memory, fuel, count = line.split()
        cases.append((bytes.fromhex(frame),bytes.fromhex(memory),int(fuel),int(count)))
    elf = linux_fixture(sys.argv[1],cases,tmp)
    from platform import machine, system
    runner = [] if system()=="Linux" and machine() in ("aarch64","arm64") else [shutil.which("qemu-aarch64")]
    actual = None if runner==[None] else subprocess.check_output([*runner,elf],timeout=10)
    expected = bytearray()
    for case in cases:
        status, remaining, results, mutated = execute(program,*case)
        expected.extend(struct.pack("<QQ",status,remaining)+results+mutated)
        print(status,remaining,results.hex() or "-",mutated.hex())
    if actual is not None and actual != expected:
        raise AssertionError("AArch64 ELF execution differs from the object model")
