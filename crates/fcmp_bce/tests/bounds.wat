(module
 (memory (export "mem") 1 3)
 (func (export "dom") (param $p i32) (param $q i32) (result i32)
    local.get $p i64.load offset=12 drop local.get $p i32.load offset=2)
 (func (export "grow") (param $p i32) (param $delta i32) (result i32)
    local.get $p i32.load offset=5 drop local.get $delta memory.grow drop
    local.get $p i32.load8_u offset=1)
 (func (export "join") (param $p i32) (param $flag i32) (result i32)
    local.get $flag if local.get $p i32.load offset=8 drop end
    local.get $p i32.load16_u)
 (func (export "constant") (result i32)
    i32.const 65535 i32.load8_u)
 (func (export "partial") (result i32)
    i32.const 65535 i32.load16_u)
 (func (export "masked") (param $x i32) (result i32)
    local.get $x i32.const 1023 i32.and i32.load offset=700)
 (func (export "loop") (param $p i32) (param $k i32) (result i32)
    (local $r i32) local.get $p i32.load offset=9 drop
    block $end loop $next local.get $k i32.eqz br_if $end
    local.get $p i32.load local.set $r
    local.get $p i32.load8_u drop local.get $p i32.const 1 i32.add local.set $p
    local.get $k i32.const 1 i32.sub local.set $k br $next end end local.get $r)
 (func (export "store") (param $p i32) (param $v i32) (result i32)
    local.get $p local.get $v i32.store offset=2
    local.get $p i32.load8_u offset=5)
 (func (export "wideend") (param $p i32) (result i32)
    local.get $p i32.load8_u drop
    local.get $p i32.load offset=4294967295)
 (func (export "branchdom") (param $p i32) (param $c i32) (result i32)
    local.get $p i32.load16_u offset=5 drop
    local.get $c if (result i32) local.get $p i32.load8_u
    else local.get $p i32.load16_u offset=2 end)
 (func $helper i32.const 0 i32.const 31 i32.store8)
 (func (export "call") (param $p i32) (result i32)
    local.get $p i32.load drop call $helper local.get $p i32.load8_u)
 (func (export "wrap") (param $p i32) (result i32)
    local.get $p i32.const 1 i32.add i32.load8_u)
 (func (export "simd") (param $p i32) (result i32)
    local.get $p v128.load drop local.get $p v128.load32_zero offset=12 i32x4.extract_lane 0)
 (func (export "bulk") (param $p i32) (param $len i32) (result i32)
   local.get $p i32.const 52 local.get $len memory.fill local.get $p i32.load8_u)
 (func (export "short_first") (param $p i32) (result i32)
   local.get $p i32.load8_u drop local.get $p i32.load16_u)
)
