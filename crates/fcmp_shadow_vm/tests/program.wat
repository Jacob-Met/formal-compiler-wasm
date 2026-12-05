(module
  (type $unary (func (param i32) (result i32)))
  (import "env" "tick" (func $tick (type $unary)))
  (memory (export "mem") 1 3)
  (table (export "callbacks") 4 12 funcref)
  (table $refs 3 8 externref)
  (global $g (mut i32) (i32.const 0))
  (data (i32.const 5) "abc")
  (data $packet "wxyz")
  (elem (i32.const 0) func $tick $twice $wide)
  (func $twice (type $unary) local.get 0 i32.const 2 i32.mul)
  (func $wide (result i64) i64.const 7)
  (func $start i32.const 3 call $tick global.set $g)
  (start $start)
  (func (export "state") (result i32) global.get $g)
  (func (export "dispatch") (param i32 i32) (result i32)
     local.get 1 local.get 0 call_indirect (type $unary))
  (func (export "spin") (loop $spin br $spin))
  (func $rec (export "depth") (param i32) (result i32)
    local.get 0 i32.eqz if (result i32) i32.const 9 else
    local.get 0 i32.const 1 i32.sub call $rec end)
  (func (export "grow") (param i32) (result i32) local.get 0 memory.grow)
  (func (export "fill") (param i32 i32 i32) local.get 0 local.get 1 local.get 2 memory.fill)
  (func (export "bulk") (param i32) (result i32)
    local.get 0 i32.const 0 i32.const 4 memory.init $packet
    local.get 0 i32.const 1 i32.add local.get 0 i32.const 4 memory.copy
    local.get 0 i32.load)
  (func (export "drop") data.drop $packet)
  (func (export "setref") (param externref) (result externref)
    i32.const 1 local.get 0 table.set $refs i32.const 1 table.get $refs)
  (func (export "vec") (param i32 i32) (result i32)
    local.get 0 local.get 1 i32x4.splat v128.store offset=3
    local.get 0 v128.load offset=3 i32x4.extract_lane 2)
  (func (export "choose") (param i32) (result i32)
    (block $out (result i32)
      i32.const 13
      (block $one (result i32)
        i32.const 8 local.get 0 br_table $one $out)
      i32.add))
  (func (export "mix") (param i32 i32) (result i32)
    (local $a i32)
    local.get 1 i32.const 65531 i32.and local.set $a
    local.get $a local.get 0 i32.const 17 i32.mul local.get 1 i32.xor i32.store
    local.get $a i32.load)
  (elem $passive func $twice $tick)
  (func (export "tables") (param i32) (result i32)
    i32.const 2 i32.const 0 i32.const 2 table.init 0 $passive
    i32.const 1 i32.const 2 i32.const 2 table.copy 0 0
    local.get 0 i32.const 2 call_indirect (type $unary))
  (func (export "dropelems") elem.drop $passive)
  (func (export "refgrow") (param externref i32) (result i32)
    local.get 0 local.get 1 table.grow $refs)
  (func (export "refat") (param i32) (result externref)
    local.get 0 table.get $refs)
  (func (export "loop") (param i32) (result i32 i32)
    (local $sum i32)
    (block $done
      (loop $again
        local.get 0 i32.eqz br_if $done
        local.get $sum local.get 0 i32.add local.set $sum
        local.get 0 i32.const 1 i32.sub local.set 0
        br $again))
    local.get $sum local.get 0)
  (func (export "divide") (param i32 i32) (result i32) local.get 0 local.get 1 i32.div_s)
)
