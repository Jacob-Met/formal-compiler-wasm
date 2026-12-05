(module
 (func (export "run") (param i32) (result i32)
  f32.const nan:0x412345 i32.reinterpret_f32 local.get 0 i32.xor))