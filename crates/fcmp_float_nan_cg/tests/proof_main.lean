
open TruncSatClampingSoundness
def main (args : List String) : IO Unit := do
  let rows := (← IO.FS.readFile args.head!).trimAscii.toString.splitOn "\n"
  for row in rows do
    match (row.splitOn " ").map String.toNat! with
    | [id,bits,status,word] =>
      let target : Target := match (id%8)/4,id%2 with
        | 0,0 => .i32 | 0,_ => .u32 | _,0 => .i64 | _,_ => .u64
      let f := if id/2%2==0 then decode32 (BitVec.ofNat 32 bits) else decode64 (BitVec.ofNat 64 bits)
      let result := if id ≥ 8 then some (saturating target f) else trapping target f
      match result with
      | none => unless status == 2 do throw (IO.userError row)
      | some v =>
        let width := if id/4%2==0 then 32 else 64
        unless status == 0 && (BitVec.ofInt width v).toNat == word do throw (IO.userError row)
    | _ => throw (IO.userError row)
  IO.println s!"{rows.length} conversions matched the W11G word decoder"
