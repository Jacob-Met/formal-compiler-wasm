(module (memory 1)
 (func (export "run") (param $x i32) (result i32) (local $q i32)
  i32.const 4 i32.const 4 i32.load i32.const 1 i32.add i32.store
  local.get $x i32.const -1 i32.div_s local.set $q
  i32.const 0 local.get $q i32.store
  i32.const 100 local.get $x i32.div_s))