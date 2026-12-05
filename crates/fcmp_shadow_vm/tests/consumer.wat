(module
  (type $unary (func (param i32) (result i32)))
  (import "core" "mem" (memory 1 3))
  (import "core" "callbacks" (table 4 12 funcref))
  (func (export "read") (param i32) (result i32) local.get 0 i32.load)
  (func (export "indirect") (param i32) (result i32) local.get 0 i32.const 1 call_indirect (type $unary))
)
