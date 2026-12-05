(module
  (import "env" "offset" (global i64))
  (global $n (mut i32) (i32.const 0))
  (memory 1)
  (func $start i32.const 7 global.set $n)
  (start $start)
  (func (export "read") (param i32) (result i32)
    local.get 0 if unreachable end
    global.get $n)
)
