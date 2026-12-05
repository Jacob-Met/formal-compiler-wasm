(module
 (type $u (func (param i32) (result i32)))
 (import "e" "inc" (func $inc (type $u)))
 (import "e" "inc" (func $again (type $u)))
 (import "e" "base" (global $base i32))
 (import "e" "mem" (memory 1 5))
 (import "e" "tab" (table 2 funcref))
 (data (global.get $base) "Q")
 (func $start i32.const 6 i32.const 2 call $inc i32.store8)
 (start $start)
 (func (export "probe") (result i32)
   global.get $base i32.load8_u
   i32.const 6 i32.load8_u i32.add
   i32.const 9 i32.load8_u i32.add
   call $again i32.const 1 call_indirect (type $u))
)
