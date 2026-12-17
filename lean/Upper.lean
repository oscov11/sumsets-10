import Result54
import Exhaust55

namespace Oscov

-- At score 55 every unordered pair must contribute a new value.
theorem sound55 (b : Nat) (ys xs : List Nat)
    (h : Fits b ys) (len : ys.length + xs.length = 10)
    (ok : search55 b ys.length xs (accum xs) = true)
    (high : 55 ≤ score (ys.reverse ++ xs)) :
    False := by
  induction b generalizing ys xs with
  | zero =>
    have v : ys = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (fits_len h))
    subst ys
    rw [search55] at ok
    simp at ok
    have g : (accum xs).count = score xs := (sync xs).1
    simp at high ⊢
    unfold tri at ok
    simp [g,show ¬ score xs < 55 by omega] at ok
  | succ b ih =>
    have t := growth ys xs
    rw [len] at t
    have g : (accum xs).count = score xs := (sync xs).1
    have e : 10 - ys.length = xs.length := by omega
    have nonprune : ¬ (accum xs).count < tri (10-ys.length) := by
      rw [g,e]; change score (ys.reverse ++ xs) + tri xs.length ≤ score xs + 55 at t
      omega
    rw [search55, if_neg nonprune] at ok
    cases ys with
    | nil => simp at ok
    | cons y ys =>
      have tlen := fits_len h
      rw [List.length_cons] at tlen
      rw [Fits] at h
      rw [List.length_cons,if_neg (by omega),if_neg (by omega),Bool.and_eq_true] at ok
      by_cases eq : y = b+1
      · subst y
        rw [List.reverse_cons,List.append_assoc,List.singleton_append] at high
        apply ih ys ((b+1)::xs) (by simpa using h.2.2)
        · simp only [List.length_cons] at *; omega
        · exact ok.1
        · exact high
      · exact ih (y::ys) xs (by rw [Fits];exact ⟨h.1,by omega,h.2.2⟩) len ok.2 high

theorem upper55 : Exact 55 54 := by
  obtain ⟨X, legal, hit, _⟩ := S54.firstAP.1
  refine ⟨⟨X, legal, hit⟩, ?_⟩
  intro Y h
  by_cases top : 55 ∈ Y
  · obtain ⟨ys,y,rfl⟩ := splitLast h.1
    have order : (y::ys).Pairwise (· > ·) := by
      have u := List.pairwise_reverse.mpr (show (ys.reverse ++ [y]).Pairwise (fun a b => b > a) from h.2.1)
      simpa using u
    have endpt : y = 55 := by
      have u := (h.2.2 y (by simp)).2
      simp only [List.mem_append,List.mem_reverse,List.mem_singleton] at top
      rcases top with m | e
      · have := (List.pairwise_cons.mp order).1 55 m
        omega
      · exact e.symm
    subst y
    have f := to_fits (b := 55) order (by
      intro x hx
      exact h.2.2 x (by simp at hx ⊢; exact hx.symm))
    rw [Fits] at f
    have l : ys.length = 9 := by have := h.1; simp at this; omega
    have avoid := sound55 54 ys [55] f.2.2 (by simp [l]) (by rw [l]; exact exhaust55)
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge avoid)
  · have legal54 : Legal 54 Y := by
      refine ⟨h.1,h.2.1,?_⟩
      intro x hx
      have b := h.2.2 x hx
      have ne : x ≠ 55 := by rintro rfl; exact top hx
      omega
    exact (S54.classify 54 (by decide) Y legal54).1

-- The zero-based ten-mark ruler 0,1,6,10,23,26,34,41,53,55 shifted by one.
def ruler : List Nat := [1,2,7,11,24,27,35,42,54,56]

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem hitRuler : score ruler = 55 := by decide +kernel

theorem cap55 (X : List Nat) (size : X.length = 10) : score X ≤ 55 := by
  have t := growth X.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,size] at t
  exact t

theorem saturated (n : Nat) (lo : 56 ≤ n) : Exact n 55 :=
  ⟨⟨ruler,weaken (by simp [Legal,ruler,List.pairwise_cons]) lo,hitRuler⟩,
   fun X h => cap55 X h.1⟩

#print axioms upper55
#print axioms cap55
#print axioms hitRuler
#print axioms saturated
end Oscov
