import Main

-- Emit the formal column at all positions used by the independent checks.
def main : IO Unit := do
  IO.println "n,s_10_n"
  for n in [10:57] do
    IO.println s!"{n},{Oscov.s10 n}"
