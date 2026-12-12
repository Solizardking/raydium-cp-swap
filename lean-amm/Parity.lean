import ConstantProduct

def main : List String → IO UInt32
  | [path] => do
    let rows ← IO.FS.lines path
    for row in rows do
      match (row.splitOn " ").map String.toNat? with
      | [some x, some y, some d, some out] =>
        let p : LeanAMM.Pool := ⟨x, y⟩
        IO.println s!"{LeanAMM.exactIn p d} {LeanAMM.exactOut p out}"
      | _ => throw (IO.userError s!"invalid fixture: {row}")
    pure 0
  | _ => pure 2
