import Search
namespace Oscov
def small (b r : Nat) (xs : List Nat) (s : Acc) : Bool :=
  if s.count + 3 < tri (10-r) then true
  else if r = 0 then false
  else match b with
    | 0 => true
    | k+1 => if k+1 < r then true else
      small k (r-1) ((k+1)::xs) (addRow (k+1) ((k+1)::xs) s) && small k r xs s
termination_by structural b

end Oscov
