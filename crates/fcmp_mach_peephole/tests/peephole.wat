(module
  (memory (export "mem") 1)
  (func (export "zero") (param i64 i64) (result i32)
    local.get 0 local.get 1 i64.sub i64.eqz)
  (func (export "store") (param i32 i64 i64) (result i32)
    local.get 0 local.get 1 i64.store
    local.get 0 local.get 2 i64.store offset=8
    i32.const 0)
  (func (export "load") (param i32) (result i64)
    (local i64)
    local.get 0 i64.load local.set 1
    local.get 0 i64.load offset=8
    local.get 1 i64.sub)
  (func (export "extend") (param i32 i32) (result i64)
    local.get 0 local.get 1 i32.sub i64.extend_i32_u)
  (func (export "choose") (param i32 i32 i32) (result i32)
    local.get 0 if (result i32) local.get 1 else local.get 2 end)
  (func (export "unsupported") (param f64) (result f64)
    local.get 0 f64.sqrt))
