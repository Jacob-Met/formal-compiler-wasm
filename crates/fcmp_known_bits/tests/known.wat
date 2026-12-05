(module
 (memory (export "mem") 1 2)
 (func (export "redundant") (param $x i32) (result i32)
   local.get $x i32.const 255 i32.and i32.const 65535 i32.and)
 (func (export "unsigned") (param $x i32) (result i32)
   local.get $x i32.const -2147483648 i32.or i32.const 256 i32.lt_u)
 (func (export "join") (param $x i32) (param $y i32) (param $flag i32) (result i32)
   local.get $flag if (result i32)
     local.get $x i32.const 15 i32.and else local.get $y i32.const 31 i32.and end
   i32.const 256 i32.lt_u)
 (func (export "wrap") (param $x i32) (result i32)
   local.get $x i32.const 3 i32.and i32.const -2 i32.add i32.const 3 i32.lt_u)
 (func (export "loop") (param $n i32) (param $v i32) (result i32)
   (local $i i32) i32.const -3 local.set $i
   block $exit loop $again local.get $n i32.eqz br_if $exit
   local.get $i i32.const 1 i32.add local.set $i
   local.get $n i32.const 1 i32.sub local.set $n br $again end end
   local.get $i local.get $v i32.lt_u)
 (func (export "guard") (param $x i32) (param $ptr i32) (result i32)
   local.get $x i32.const 7 i32.and i32.const 8 i32.lt_u if (result i32)
     local.get $ptr local.get $x i32.store8 local.get $ptr i32.load8_u
   else unreachable end)
 (func (export "trap") (param $x i32) (param $ptr i32) (result i32)
   local.get $ptr local.get $x i32.store
   i32.const 1 local.get $x i32.div_u i32.const 0 i32.and)
 (func (export "shift") (param $x i32) (param $s i32) (result i32)
   local.get $x i32.const 255 i32.and local.get $s i32.const 33 i32.or
   i32.shr_u i32.const 128 i32.lt_u)
 (func (export "sext") (param $x i32) (result i64)
   local.get $x i32.extend8_s i64.extend_i32_s i64.const 47 i64.shr_s)
 (func (export "wide") (param $x i64) (result i32)
   local.get $x i64.const 4294967295 i64.and i64.const 4294967296 i64.lt_u)
 (func (export "zext") (param $x i32) (result i32)
   local.get $x i64.extend_i32_u i64.const 4294967296 i64.lt_u)
 (func (export "ripple") (param $x i32) (result i32)
   local.get $x i32.const -16 i32.and i32.const 15 i32.add i32.const 15 i32.and)
)
