const fs=require('fs');
function sec(id,a){return [id,a.length,...a];}
const funcs=[];
for(let id=0;id<16;id++){
 const k=id%8, f=(k>>1)&1, w=k>>2, bt=f?126:127, out=w?126:127;
 const op=id>=8?[252,k]:[k>=4?174+k-4:168+k];
 const body=[0,32,0,190+f,...op,11];
 const m=new WebAssembly.Module(Uint8Array.from([0,97,115,109,1,0,0,0,...sec(1,[1,96,1,bt,1,out]),
  ...sec(3,[1,0]),...sec(7,[1,1,102,0,0]),...sec(10,[1,body.length,...body])]));
 funcs.push(new WebAssembly.Instance(m).exports.f);
}
const table=fs.readFileSync(process.argv[2]);let checked=0;
for(let i=0;i<table.length;i+=48){
 const v=j=>table.readBigUInt64LE(i+j*8);const id=Number(v(0)),k=id%8;
 if(v(3)===5n)continue;
 const x=v(1);let actual;
 try{const out=funcs[id]((k&2)?x:Number(x&0xffffffffn));actual=BigInt.asUintN((k&4)?64:32,BigInt(out));}
 catch(e){if(!(e instanceof WebAssembly.RuntimeError))throw e;actual=null;}
 if((actual===null?2n:0n)!==v(3)||(actual!==null&&actual!==v(4)))throw Error('V8 case '+i+' '+v(1));
 checked++;
}
if(!checked)throw Error('empty corpus');console.log(checked+' V8 conversions');
