// Build one in-memory Wasm module, independently meter each instruction, and
// execute each case on a freshly initialized linear memory using V8.
'use strict';
const fs = require('node:fs');
const cases = fs.readFileSync(0,'utf8').trim().split('\n').map(line => {
  const [fuel, code] = line.split(';');
  return { fuel: Number(fuel), code: code.split('/').map(part => [...Buffer.from(part,'hex')]) };
});
function leb(n) {
  const result = [];
  do { const low=n%128;n=Math.floor(n/128);result.push(low+(n?128:0)); } while(n);
  return result;
}
const section=(id,payload)=>[id,...leb(payload.length),...payload];
function exported(name,kind,index) {const chars=[...Buffer.from(name)];return [...leb(chars.length),...chars,kind,...leb(index)];}
const meter=[0x23,0,0x45,0x04,0x40,0x00,0x0b,0x23,0,0x41,1,0x6b,0x24,0];
const bodies=cases.flatMap(c=>{
  const body=[0,...c.code.flatMap(op=>[...meter,...op])];return [...leb(body.length),...body];
});
const exportsList=[...exported('m',2,0),...exported('fuel',3,0),...cases.flatMap((_,i)=>exported('f'+i,0,i))];
const bytes=Buffer.from([0,97,115,109,1,0,0,0,...section(1,[1,0x60,0,0]),
  ...section(3,[...leb(cases.length),...cases.map(()=>0)]),...section(5,[1,0,1]),
  ...section(6,[1,0x7f,1,0x41,0,0x0b]),...section(7,[...leb(cases.length+2),...exportsList]),
  ...section(10,[...leb(cases.length),...bodies])]);
const wasm=new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;
const memory=new Uint8Array(wasm.m.buffer);
const initial=Uint8Array.from({length:65536},(_,i)=>(i*73+19)&255);
function hash() {
  let lo=0x84222325,hi=0xcbf29ce4;
  for(const b of memory){lo=(lo^b)>>>0;const p=lo*435;hi=(Math.imul(hi,435)+Math.imul(lo,256)+Math.floor(p/4294967296))>>>0;lo=p>>>0;}
  return ((BigInt(hi)<<32n)|BigInt(lo)).toString();
}
for (const [i,c] of cases.entries()){
  memory.set(initial);wasm.fuel.value=c.fuel;
  let result='ok';
  try{wasm['f'+i]();}catch(e){
    if(!(e instanceof WebAssembly.RuntimeError))throw e;
    if(e.message.includes('unreachable'))result='fuel';
    else if(e.message.includes('bounds'))result='oob';else throw e;
  }
  console.log(result,wasm.fuel.value,hash(),Buffer.from(memory.subarray(128,144)).toString('hex'));
}
