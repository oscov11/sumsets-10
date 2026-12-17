import Meaning
namespace Oscov

theorem row_growth (x : Nat) (ys l : List Nat) :
    (row x ys l).length ≤ l.length + ys.length := by
  induction ys generalizing l with
  | nil => simp [row]
  | cons y ys ih =>
    rw [row,List.length_cons]
    have t := ih (put (x+y) l)
    have p : (put (x+y) l).length ≤ l.length+1 := by
      unfold put; split <;> simp
    omega

theorem tri_succ (n : Nat) : tri (n+1) = tri n + (n+1) := by
  have h : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  unfold tri
  rw [h]; omega

theorem growth (ys xs : List Nat) :
    score (ys.reverse ++ xs) + tri xs.length ≤
    score xs + tri (ys.length + xs.length) := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    have t := ih (y::xs)
    have u : score (y::xs) ≤ score xs + (xs.length+1) :=
      row_growth y (y::xs) (sumset xs)
    rw [List.length_cons,tri_succ] at t
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        show ys.length+1+xs.length = ys.length+(xs.length+1) by omega]
    omega

-- Decreasing list in 1,...,b.
def Fits (b : Nat) : List Nat → Prop
 | [] => True
 | y::ys => 0 < y ∧ y ≤ b ∧ Fits (y-1) ys

theorem fits_len {b : Nat} {ys : List Nat} (h : Fits b ys) : ys.length ≤ b := by
  induction ys generalizing b with
  | nil => simp
  | cons y ys ih =>
    rw [Fits] at h
    have := ih h.2.2
    rw [List.length_cons]; omega

end Oscov
