(module
 (type $unary (func (param i32) (result i32)))
 (memory (export "mem") 1 2)
 (table 3 4 funcref)
 (global $g (mut i32) (i32.const 0))
 (data (i32.const 23) "ABC")
 (data $packet "abcd")
 (elem (i32.const 0) func $twice $wide)
 (func $twice (export "twice") (type $unary) local.get 0 i32.const 2 i32.mul)
 (func $wide (result i64) i64.const 1)
 (func $start i32.const 5 global.set $g)
 (start $start)
 (func (export "mix") (param i32 i32 i32) (result i32 i32)
   (local $tmp i32)
   block $done loop $again
     local.get 2 i32.eqz br_if $done
     local.get 0 local.set $tmp
     local.get 1 local.set 0
     local.get $tmp local.get 1 i32.add local.set 1
     local.get 2 i32.const 1 i32.sub local.set 2
     br $again
   end end
   local.get 0 local.get 1)
 (func (export "branch") (param i32 i32) (result i32)
   block $outer block $mid block $inner
   local.get 0 br_table $inner $mid $outer
   end local.get 1 call $twice return
   end local.get 1 i32.const 3 i32.add return
   end global.get $g)
 (func (export "div") (param i32 i32) (result i32) local.get 0 local.get 1 i32.div_s)
 (func (export "truncate") (param f64) (result i32) local.get 0 i32.trunc_f64_s)
 (func (export "memop") (param i32 i32) (result i32)
   local.get 0 local.get 1 i64.extend_i32_s i64.store32 offset=1 align=1
   local.get 0 i32.load16_s offset=2 align=1)
 (func (export "bulk") (param i32 i32 i32) local.get 0 local.get 1 local.get 2 memory.copy)
 (func (export "init") (param i32) local.get 0 i32.const 0 i32.const 4 memory.init $packet data.drop $packet)
 (func (export "simd") (param i32 i32) (result i32)
   local.get 0 local.get 1 i32x4.splat v128.store offset=3 align=1
   local.get 0 v128.load offset=3 align=1 i32x4.extract_lane 2)
 (func (export "indirect") (param i32 i32) (result i32) local.get 1 local.get 0 call_indirect (type $unary))
 (func (export "grow") (param i32) (result i32) local.get 0 memory.grow)
 (func (export "ref") (param externref) (result externref) local.get 0)
)
