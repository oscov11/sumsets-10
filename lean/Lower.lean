import Common
import Exhaust30
namespace Oscov

theorem scan_sound (cap b : Nat) (ys xs : List Nat) (h : Fits b ys)
    (ok : scan30 cap b ys.length xs (accum xs) = true) :
    score (ys.reverse ++ xs) ≤ cap := by
  induction b generalizing ys xs with
  | zero =>
    have v := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (fits_len h))
    subst ys
    have g : (accum xs).count = score xs := (sync xs).1
    rw [scan30] at ok
    simpa [g] using ok
  | succ b ih =>
    rw [scan30] at ok
    cases ys with
    | nil =>
      have g : (accum xs).count = score xs := (sync xs).1
      simpa [g] using ok
    | cons y ys =>
      have len := fits_len h
      rw [List.length_cons] at len
      rw [Fits] at h
      rw [List.length_cons,if_neg (by omega),if_neg (by omega),Bool.and_eq_true] at ok
      by_cases eq : y = b+1
      · subst y
        rw [List.reverse_cons,List.append_assoc,List.singleton_append]
        exact ih ys ((b+1)::xs) (by simpa using h.2.2) ok.1
      · exact ih (y::ys) xs (by rw [Fits];exact ⟨h.1,by omega,h.2.2⟩) ok.2

theorem small_mono (a b : Nat) (le : a ≤ b) : smallBound a ≤ smallBound b := by
  unfold smallBound
  repeat' first | omega | split

theorem small_upper (n : Nat) (hi : n ≤ 30) (X : List Nat) (h : Legal n X) :
    score X ≤ smallBound n := by
  obtain ⟨ys,y,rfl⟩ := splitLast h.1
  have top := (h.2.2 y (by simp)).2
  have order : (y::ys).Pairwise (· > ·) := by
    have u := List.pairwise_reverse.mpr (show (ys.reverse ++ [y]).Pairwise (fun a b => b > a) from h.2.1)
    simpa using u
  have f := to_fits (b := n) order (by
    intro x hx
    exact h.2.2 x (by simp at hx ⊢; exact hx.symm))
  rw [Fits] at f
  have l : ys.length = 9 := by have := h.1; simp at this; omega
  have q : lastCheck y = true := List.all_eq_true.mp checkSmall y (List.mem_range.mpr (by omega))
  exact Nat.le_trans (scan_sound (smallBound y) (y-1) ys [y] f.2.2 (by rw [l]; exact q))
    (small_mono y n top)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def lowerWitness : Nat → List Nat
  | 10 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  | 11 => [1, 2, 3, 4, 5, 6, 8, 9, 10, 11]
  | 12 => [1, 2, 3, 4, 5, 6, 9, 10, 11, 12]
  | 13 => [1, 2, 3, 4, 5, 9, 10, 11, 12, 13]
  | 14 => [1, 2, 3, 4, 5, 10, 11, 12, 13, 14]
  | 15 => [1, 2, 3, 4, 5, 9, 12, 13, 14, 15]
  | 16 => [1, 2, 3, 4, 5, 9, 13, 14, 15, 16]
  | 17 => [1, 2, 3, 4, 6, 10, 14, 15, 16, 17]
  | 18 => [1, 2, 3, 4, 7, 11, 15, 16, 17, 18]
  | 19 => [1, 2, 3, 4, 8, 12, 16, 17, 18, 19]
  | 20 => [1, 2, 3, 6, 9, 12, 15, 18, 19, 20]
  | 21 => [1, 2, 4, 5, 10, 12, 17, 18, 20, 21]
  | 22 => [1, 2, 4, 5, 10, 12, 17, 18, 20, 21]
  | 23 => [1, 2, 3, 7, 10, 14, 17, 21, 22, 23]
  | 24 => [1, 2, 3, 7, 10, 14, 17, 21, 22, 23]
  | 25 => [1, 2, 4, 7, 11, 15, 19, 22, 24, 25]
  | 26 => [1, 2, 4, 7, 11, 15, 19, 22, 24, 25]
  | 27 => [1, 2, 4, 9, 13, 15, 19, 24, 26, 27]
  | 28 => [1, 2, 4, 9, 13, 15, 19, 24, 26, 27]
  | 29 => [1, 2, 4, 9, 13, 15, 19, 24, 26, 27]
  | 30 => [1, 2, 4, 8, 13, 18, 23, 27, 29, 30]
  | _ => []

theorem low_hits : ∀ i ∈ List.range 21, Legal (i+10) (lowerWitness (i+10)) ∧
    score (lowerWitness (i+10)) = smallBound (i+10) := by
  unfold Legal
  decide +kernel

theorem lower (n : Nat) (lo : 10 ≤ n) (hi : n ≤ 30) : Exact n (smallBound n) := by
  have q := low_hits (n-10) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at q
  exact ⟨⟨lowerWitness n,q⟩,small_upper n hi⟩

end Oscov
