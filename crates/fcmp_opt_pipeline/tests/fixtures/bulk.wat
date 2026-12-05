(module (memory 1)
 (func (export "run") (param $x i32) (result i32)
  i32.const 0 i32.const 93 local.get $x i32.const 127 i32.and memory.fill
  i32.const 8 i32.const 0 local.get $x i32.const 127 i32.and memory.copy
  i32.const 0 i32.load))