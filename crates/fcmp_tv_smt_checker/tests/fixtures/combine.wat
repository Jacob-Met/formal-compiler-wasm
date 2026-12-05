(module (memory 1) (func (export "run") (param $x i32) (result i32)
 i32.const 0 local.get $x local.get $x i32.xor i32.store
 local.get $x i32.const 0 i32.add))