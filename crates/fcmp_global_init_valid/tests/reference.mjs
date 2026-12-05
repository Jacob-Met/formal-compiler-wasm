import { readFileSync } from 'node:fs';
const rows = readFileSync(0,'utf8').trim().split('\n');
for (const [n,row] of rows.entries()) {
    const [offsetText,hex] = row.split(' ');
    const offset = Number(offsetText);
    const out = new WebAssembly.Global({value:'i32',mutable:true},0);
    const memory = new WebAssembly.Memory({initial:1,maximum:2});
    let calls = 0;
    const observe = () => {
        if (out.value !== offset || new Uint8Array(memory.buffer)[offset+1] !== 187) throw Error('start order');
        calls++;
    };
    const binary = Buffer.from(hex,'hex');
    const instance = new WebAssembly.Instance(new WebAssembly.Module(binary),{m:{off:offset,out,memory,observe}});
    if (instance.exports.mem !== memory || instance.exports.ref.value === null) throw Error('lost address identity');
    let hash = 0xcbf29ce484222325n;
    for (const b of new Uint8Array(memory.buffer)) hash = BigInt.asUintN(64,(hash ^ BigInt(b))*0x100000001b3n);
    console.log(n,instance.exports.copy.value,calls,hash.toString(16).padStart(16,'0'));
}
