import Std
namespace Oscov

def A : List Nat := [1,2,8,12,28,30,33,42,45,47]
def B : List Nat := [1,3,6,15,18,20,36,40,46,47]

structure Acc where
  lo : Nat
  hi : Nat
  count : Nat
  deriving Repr

@[inline] def insertSum (v : Nat) (s : Acc) : Acc :=
  if v < 48 then
    if s.lo.testBit v then s else ⟨s.lo ||| (1 <<< v), s.hi, s.count+1⟩
  else
    if s.hi.testBit (v-48) then s else ⟨s.lo, s.hi ||| (1 <<< (v-48)), s.count+1⟩

def addRow (x : Nat) (ys : List Nat) (s : Acc) : Acc :=
  match ys with
  | [] => s
  | y::us => addRow x us (insertSum (x+y) s)

def accum : List Nat → Acc
  | [] => ⟨0,0,0⟩
  | x::xs => addRow x (x::xs) (accum xs)

def tri (m : Nat) : Nat := m*(m+1)/2

end Oscov
