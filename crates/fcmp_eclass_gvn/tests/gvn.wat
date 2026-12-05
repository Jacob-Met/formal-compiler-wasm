(module
  (memory (export "mem") 1)
  (global $immutable i32 (i32.const 17))
  (global $mutable (mut i32) (i32.const 4))

  (func (export "diamond") (param i32 i32 i32) (result i32) (local i32)
    local.get 2 if (result i32)
      local.get 0 local.get 1 i32.add
      local.get 1 local.get 0 i32.add i32.xor
    else
      local.get 1 local.get 0 i32.add
    end local.set 3
    local.get 0 local.get 1 i32.add local.get 3 i32.sub)

  (func (export "memory") (param i32 i32 i32) (result i32)
    local.get 2 i32.load
    local.get 2 local.get 1 local.get 0 i32.add i32.store
    local.get 0 local.get 1 i32.add
    local.get 2 i32.load i32.add i32.sub)

  (func $bump global.get $mutable i32.const 1 i32.add global.set $mutable)
  (func (export "globals") (result i32)
    global.get $mutable call $bump global.get $mutable i32.sub
    global.get $immutable global.get $immutable i32.add i32.add)

  (func (export "trap") (param i32 i32) (result i32)
    local.get 0 local.get 1 i32.div_s local.get 0 local.get 1 i32.div_s i32.add)

  (func (export "lanes") (param i32 i32) (result i32) (local v128)
    local.get 0 i32x4.splat local.get 1 i32x4.splat i32x4.add
    local.get 1 i32x4.splat local.get 0 i32x4.splat i32x4.add v128.xor
    v128.const i32x4 2 4 6 8 v128.or
    local.tee 2 i32x4.extract_lane 0
    local.get 2 i32x4.extract_lane 3 i32.sub)

  (func (export "loop") (param $a i32) (param $b i32) (param $n i32) (result i32)
    (local $sum i32)
    local.get $a local.get $b i32.add local.set $sum
    block $done
      loop $again
        local.get $n i32.eqz br_if $done
        local.get $b local.get $a i32.add local.get $sum i32.add local.set $sum
        local.get $n i32.const 1 i32.sub local.set $n
        br $again
      end
    end local.get $sum)

  (func (export "ordered") (param i32 i32) (result i32)
    local.get 0 local.get 1 i32.sub local.get 1 local.get 0 i32.sub i32.xor)

  (func (export "dispatch") (param i32 i32) (result i32)
    block $exit (result i32)
      block $inner (result i32)
        local.get 0 local.get 1 i32.add
        local.get 1 local.get 0 i32.add br_table $inner $exit
      end i32.const 1 i32.add
    end)
)
