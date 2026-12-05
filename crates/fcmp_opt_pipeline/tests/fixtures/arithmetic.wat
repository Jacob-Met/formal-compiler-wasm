(module (memory 1)
 (func (export "run") (param $x i32) (result i32) (local $a i32) (local $b i32)
  i32.const 0 i32.const 0 i32.load i32.const 1 i32.add i32.store
  local.get $x i32.const 1 i32.add local.set $a
  local.get $x i32.const 1 i32.add local.set $b
  i32.const 5 i32.const 7 i32.add i32.const 12 i32.eq
  if (result i32)
   local.get $a local.get $b i32.add i32.const 7 i32.div_s
  else unreachable end))