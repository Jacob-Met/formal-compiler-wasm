(module (memory 1) (func (export "run") (param $x i32) (result i32)
 (local $a i32) (local $b i32)
 local.get $x i32.const 7 i32.add local.set $a
 local.get $x i32.const 7 i32.add local.set $b
 i32.const 0 local.get $a local.get $b i32.xor i32.store
 local.get $a local.get $b i32.add))