(module (memory 1)
 (func (export "run") (param $x i32) (result i32)
  (local $i i32) (local $acc i32)
  block $done loop $again
   local.get $i local.get $x i32.const 7 i32.and i32.ge_u br_if $done
   local.get $acc local.get $x i32.const 13 i32.mul i32.add local.set $acc
   i32.const 8 local.get $i i32.const 4 i32.mul i32.add local.get $acc i32.store
   local.get $i i32.const 1 i32.add local.set $i br $again
  end end local.get $acc))