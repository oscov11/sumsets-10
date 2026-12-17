import Search
namespace Oscov
def search55 (b r : Nat) (xs : List Nat) (s : Acc) : Bool :=
  if s.count < tri (10-r) then true
  else if r = 0 then false
  else match b with
    | 0 => true
    | k+1 => if k+1 < r then true else
      search55 k (r-1) ((k+1)::xs) (addRow (k+1) ((k+1)::xs) s) && search55 k r xs s
termination_by structural b

end Oscov
