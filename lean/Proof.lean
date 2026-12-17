import Sound
namespace Oscov

def Legal (n : Nat) (xs : List Nat) : Prop :=
  xs.length = 10 ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n

theorem to_fits {xs : List Nat} {b : Nat} (o : xs.Pairwise (· > ·))
    (h : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ b) : Fits b xs := by
  induction xs generalizing b with
  | nil => trivial
  | cons y ys ih =>
    rw [List.pairwise_cons] at o
    have q := h y (by simp)
    rw [Fits]
    refine ⟨q.1,q.2,ih o.2 ?_⟩
    intro x hx
    have t := h x (by simp [hx])
    have u := o.1 x hx
    omega

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem hitA : score A = 53 := by decide +kernel
theorem hitB : score B = 53 := by decide +kernel

theorem examples : Legal 47 A ∧ Legal 47 B ∧ A ≠ B ∧
    (A.map (fun x => 48-x)).reverse = B := by
  simp [Legal,A,B,List.pairwise_cons]

end Oscov
