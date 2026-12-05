import { readFileSync } from 'node:fs';
const [hex,...cases]=readFileSync(0,'utf8').trim().split('\n');
const module=new WebAssembly.Module(Buffer.from(hex,'hex'));
function fnv(bytes){
  let lo=0x84222325, hi=0xcbf29ce4;
  for (const byte of bytes){
    const x=(lo^byte)>>>0;
    hi=(Math.imul(hi,435)+(x<<8)+Math.floor(x*435/4294967296))>>>0;
    lo=Math.imul(x,435)>>>0;
  }
  return hi.toString(16).padStart(8,'0')+lo.toString(16).padStart(8,'0');
}
for(const line of cases){
  const [budget,...args]=line.split(' ');
  const e=new WebAssembly.Instance(module).exports;
  e.fuel.value=BigInt.asIntN(64,BigInt(budget));e.flag.value=0;
  const mem=new Uint8Array(e.mem.buffer);
  for(let i=0;i<mem.length;i++)mem[i]=(i*13+7)&255;
  let result;
  try{result='v'+(e.run(...args.map(Number))>>>0);}
  catch(err){
    if(!(err instanceof WebAssembly.RuntimeError))throw err;
    if(e.flag.value)result='fuel';
    else if(/divide by zero/.test(err.message))result='div';
    else if(/out of bounds/.test(err.message))result='oob';
    else if(/null function|null or function|uninitialized element|signature mismatch/.test(err.message))result='indirect';
    else if(/unreachable/.test(err.message))result='unreachable';
    else throw err;
  }
  console.log(result+' '+BigInt.asUintN(64,e.fuel.value)+' '+fnv(mem));
}
