(module
  (memory (export "mem") 1 2)
  (func (export "slice") (param $p i32) (param $v i32) (result i32)
    local.get $p local.get $v i32.store
    local.get $p i32.load8_u offset=1)
  (func (export "diamond") (param $p i32) (param $v i32) (param $c i32) (result i32)
    local.get $p local.get $v i32.store
    local.get $c if local.get $p i32.const 7 i32.store8 offset=12 end
    local.get $p i32.load)
  (func (export "clobber") (param $p i32) (param $v i32) (param $q i32) (result i32)
    local.get $p local.get $v i32.store
    local.get $q i32.const 73 i32.store8
    local.get $p i32.load)
  (func $write (param $p i32) local.get $p i32.const 99 i32.store8)
  (func (export "call") (param $p i32) (param $v i32) (result i32)
    local.get $p local.get $v i32.store local.get $p call $write local.get $p i32.load)
  (func (export "repeat") (param $p i32) (result i32)
    local.get $p i32.load16_s local.get $p i32.load16_s i32.xor)
  (func (export "partial") (param $p i32) (param $v i32) (result i32)
    local.get $p local.get $v i32.store8 local.get $p i32.load)
  (func (export "branch") (param $p i32) (param $v i32) (param $c i32) (result i32)
    local.get $c if local.get $p local.get $v i32.store end local.get $p i32.load)
  (func (export "mixed") (param $p i32) (param $v i64) (result i32)
    local.get $p local.get $v i64.store nop nop
    local.get $p i32.load16_s offset=3)
  (func (export "loop") (param $p i32) (param $v i32) (param $n i32) (result i32)
    (local $r i32) local.get $p local.get $v i32.store
    block $exit loop $next local.get $n i32.eqz br_if $exit
      local.get $p i32.load local.set $r local.get $p local.get $r i32.const 1 i32.add i32.store
      local.get $n i32.const 1 i32.sub local.set $n br $next end end local.get $r)
  (func (export "top") (param $v i32) (result i32)
    i32.const 0 local.get $v i32.store
    i32.const 1 i32.load offset=4294967295)
  (func (export "absolute") (param $v i32) (result i32)
    i32.const 30 local.get $v i32.store offset=2
    i32.const 40 i32.const 0 i32.store
    i32.const 32 i32.load)
  (func (export "overlap") (param $p i32) (param $v i32) (param $c i32) (result i32)
    local.get $p local.get $v i32.store
    local.get $c if local.get $p i32.const 65 i32.store8 offset=2 end
    local.get $p i32.load)
  (func (export "uncovered") (param $p i32) (param $v i32) (result i32)
    local.get $p local.get $v i32.store local.get $p i32.load8_u offset=4)
  (func (export "mutable_addr") (param $p i32) (param $v i32) (param $n i32) (result i32)
    (local $r i32) local.get $p local.get $v i32.store
    block $exit loop $next local.get $n i32.eqz br_if $exit
      local.get $p i32.load local.set $r local.get $p i32.const 4 i32.add local.set $p
      local.get $n i32.const 1 i32.sub local.set $n br $next end end local.get $r)
)
