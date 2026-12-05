(module (memory 1)
 (func $start i32.const 0 i32.const 19 i32.store) (start $start)
 (func (export "run") (param i32) (result i32)
  i32.const 0 i32.load local.get 0 i32.add))