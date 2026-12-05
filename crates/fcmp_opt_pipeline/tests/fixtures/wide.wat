(module (memory 1)
 (func (export "run") (param $x i64) (result i64)
  i32.const 0
  local.get $x i64.const 7 i64.div_u
  local.get $x i64.const -3 i64.rem_s i64.add
  i64.const 9223372036854775807 i64.const 1 i64.add i64.xor
  local.get $x i64.const 65 i64.shr_s i64.xor
  i64.store i32.const 0 i64.load))