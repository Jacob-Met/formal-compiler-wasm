(module (memory 1)
 (func $square (param i32) (result i32) local.get 0 local.get 0 i32.mul)
 (func (export "run") (param i32) (result i32)
  i32.const 0 local.get 0 call $square i32.store
  i32.const 0 i32.load i32.const 7 i32.div_s))