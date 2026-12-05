// Input rows are opcode, input type, arity, output type, operands, expected outcome.
'use strict';
const fs = require('node:fs');
const rows = fs.readFileSync(0, 'utf8').trim().split('\n');
function section(id, bytes) { return [id, bytes.length, ...bytes]; }
const wasmType = {i:0x7f, l:0x7e, f:0x7d, d:0x7c};
const wide = k => k==='l' || k==='d';
const regType = k => wide(k) ? wasmType.l : wasmType.i;
const shared = new WebAssembly.Memory({initial:1});
function wrapper(op, from, arity, to) {
    const params = Array(arity).fill(regType(from));
    const signature = [1, 0x60, arity+1, ...params, wasmType.i, 1, regType(to)];
    const body = [0, 0x20, arity]; // Address for storing the operation result.
    for (let i=0; i<arity; ++i) {
        body.push(0x20, i);
        if (from==='f') body.push(0xbe);
        if (from==='d') body.push(0xbf);
    }
    body.push(...(op<256 ? [op] : [0xfc,op-256]));
    if (to==='f') body.push(0xbc);
    if (to==='d') body.push(0xbd);
    body.push(wide(to)?0x37:0x36, 0,0); // store result
    body.push(0x20,arity,wide(to)?0x29:0x28,0,0,0x0b); // read it back
    const bin = [0,97,115,109,1,0,0,0,...section(1,signature),...section(2,[1,1,101,1,109,2,0,1]),...section(3,[1,0]),
        ...section(7,[2,1,102,0,0,1,109,2,0]),
        ...section(10,[1,body.length,...body])];
    return new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.from(bin)),{e:{m:shared}}).exports;
}
let key='', instance;
const memory = new Uint8Array(65536);
let checked=0;
for (const row of rows) {
    const [opcode,from,count,to,argA,argB,expected] = row.split(' ');
    const op=Number(opcode), arity=Number(count);
    const tag=[op,from,count,to].join('/');
    if(tag!==key){ instance=wrapper(op,from,arity,to); key=tag; }
    const args=[argA,argB].slice(0,arity).map(a=>wide(from)?BigInt(a):Number(BigInt(a)));
    const at=(checked%8192)*8;
    let actual;
    try {
        const value=BigInt.asUintN(wide(to)?64:32,BigInt(instance.f(...args,at)));
        actual=value.toString();
        if ((to==='f' || to==='d') && expected==='nan') {
            const dv=new DataView(instance.m.buffer);
            const fl=wide(to)?dv.getFloat64(at,true):dv.getFloat32(at,true);
            if(Number.isNaN(fl)) actual='nan';
        }
    } catch(e) {
        if(!(e instanceof WebAssembly.RuntimeError)) throw e;
        if (/divide by zero|remainder by zero/.test(e.message)) actual='zero';
        else if (/overflow|unrepresentable|float.*integer/.test(e.message)) actual='overflow';
        else throw e;
    }
    if(actual!==expected) throw Error(row+' engine='+actual);
    if(actual!=='nan' && actual!=='overflow' && actual!=='zero'){
        const v=new DataView(memory.buffer);
        if(wide(to)) v.setBigUint64(at, BigInt(expected), true);
        else v.setUint32(at,Number(expected),true);
    }
    // Arithmetic NaNs permit several payloads. Normalize after verifying the
    // engine returned a NaN. Sign-only operations always compare raw bits.
    if(actual==='nan') {
        for (const buffer of [instance.m.buffer,memory.buffer]) {
            const dv=new DataView(buffer);
            if(wide(to)) dv.setBigUint64(at,0x7ff8000000000000n,true);
            else dv.setUint32(at,0x7fc00000,true);
        }
    }
    const got = new Uint8Array(instance.m.buffer,at,8);
    for(let j=0;j<8;j++) if(got[j]!==memory[at+j]) throw Error('memory '+row);
    ++checked;
}
const hash = b => {let h=0xcbf29ce484222325n;for(const x of b)h=BigInt.asUintN(64,(h^BigInt(x))*0x100000001b3n);return h};
if(hash(memory)!==hash(new Uint8Array(instance.m.buffer))) throw Error('linear-memory hash mismatch');
console.log(checked,hash(memory).toString(16));
