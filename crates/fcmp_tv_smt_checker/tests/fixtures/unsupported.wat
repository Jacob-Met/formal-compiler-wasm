(module (memory 1) (func (export "run") (param i32) (result i32)
 local.get 0 i32x4.splat i32x4.extract_lane 0))