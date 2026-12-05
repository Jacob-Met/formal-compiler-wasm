"use strict";
// V8 compiles the executable module and owns its independent Wasm memory.
const fs = require("node:fs");
const lines = fs.readFileSync(0, "utf8").trim().split("\n");
function fnv(bytes) {
  let lo = 0x84222325, hi = 0xcbf29ce4;
  for (const b of bytes) {
    lo = (lo ^ b) >>> 0;
    const product = lo * 435;
    hi = (Math.imul(hi, 435) + Math.imul(lo, 256) + Math.floor(product / 4294967296)) >>> 0;
    lo = product >>> 0;
  }
  return hi.toString(16).padStart(8,"0")+lo.toString(16).padStart(8,"0");
}
for (const line of lines) {
  const [width, hex] = line.split(" ");
  const module = new WebAssembly.Module(Buffer.from(hex, "hex"));
  const {run,mem} = new WebAssembly.Instance(module).exports;
  const bytes = new Uint8Array(mem.buffer);
  for (let i = 0; i < 512; i++) bytes[i] = (37*i + 11) & 255;
  let result;
  try {
    run();
    result = Buffer.from(bytes.slice(2048, 2048 + Number(width))).toString("hex");
    bytes.fill(0,2048,2048 + Number(width));
  } catch (error) {
    if (!(error instanceof WebAssembly.RuntimeError)) throw error;
    result = "trap";
  }
  console.log(result+"|"+fnv(bytes));
}
