import Search
namespace Oscov

def smallBound (n : Nat) :=
  if n ≤ 21 then 2*n-1 else if n ≤ 22 then 41 else if n ≤ 24 then 43
  else if n ≤ 26 then 45 else if n ≤ 29 then 47 else 49

-- The partial list is stored in increasing order. The remaining choices lie in [1,b].
def scan30 (cap b r : Nat) (xs : List Nat) (s : Acc) : Bool :=
  if r = 0 then decide (s.count ≤ cap)
  else match b with
    | 0 => true
    | j+1 => if j+1 < r then true else
      scan30 cap j (r-1) ((j+1)::xs) (addRow (j+1) ((j+1)::xs) s) && scan30 cap j r xs s
termination_by structural b

def lastCheck (y : Nat) : Bool := scan30 (smallBound y) (y-1) 9 [y] (accum [y])
end Oscov
