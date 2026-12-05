(module (memory 1)
 (func (export "run") (param $x i32) (result i32)
  i32.const 0 local.get $x i32.store
  local.get $x i32.const 65535 i32.and local.get $x i32.store
  i32.const 0 i32.load))