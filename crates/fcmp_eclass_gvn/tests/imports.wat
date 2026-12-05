(module
  (import "env" "opaque" (func))
  (import "env" "changing" (global (mut i32)))
  (import "env" "fixed" (global i32))
  (global i32 (global.get 1))
  (func (result i32)
    global.get 0 call 0 global.get 0 i32.sub
    global.get 1 global.get 1 i32.add i32.add
    global.get 2 global.get 2 i32.add i32.add))
