(module (memory 1)
 (func (export "run") (param $x i32) (result i32)
  (local $a i32) (local $b i32) (local $t i32) (local $i i32)
  local.get $x local.set $a i32.const 5 local.set $b
  block $done loop $again
   local.get $i local.get $x i32.const 7 i32.and i32.ge_u br_if $done
   local.get $a local.set $t local.get $b local.set $a local.get $t local.set $b
   local.get $i i32.const 1 i32.add local.set $i br $again
  end end
  i32.const 0 local.get $a i32.store
  local.get $a i32.const 97 i32.mul local.get $b i32.add))