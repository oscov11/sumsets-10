import Sound
import Search54
namespace Oscov.S54

theorem sound (b : Nat) (ys xs : List Nat)
    (h : Fits b ys) (len : ys.length + xs.length = 10)
    (ok : check b ys.length xs (accum xs) = true)
    (high : 54 ≤ score (ys.reverse ++ xs)) :
    ys.reverse ++ xs ∈ catalog := by
  induction b generalizing ys xs with
  | zero =>
    have v : ys = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (fits_len h))
    subst ys
    rw [check] at ok
    simp at ok
    have g : (accum xs).count = score xs := (sync xs).1
    simp at high ⊢
    unfold tri at ok
    simp [g,show ¬ score xs + 1 < 55 by omega] at ok
    exact ok
  | succ b ih =>
    have t := growth ys xs
    rw [len] at t
    have g : (accum xs).count = score xs := (sync xs).1
    have e : 10 - ys.length = xs.length := by omega
    have nonprune : ¬ (accum xs).count + 1 < tri (10-ys.length) := by
      rw [g,e]; change score (ys.reverse ++ xs) + tri xs.length ≤ score xs + 55 at t
      omega
    rw [check, if_neg nonprune] at ok
    cases ys with
    | nil => simpa using ok
    | cons y ys =>
      have tlen := fits_len h
      rw [List.length_cons] at tlen
      rw [Fits] at h
      rw [List.length_cons,if_neg (by omega),if_neg (by omega),Bool.and_eq_true] at ok
      by_cases eq : y = b+1
      · subst y
        rw [List.reverse_cons,List.append_assoc,List.singleton_append] at high ⊢
        apply ih ys ((b+1)::xs) (by simpa using h.2.2)
        · simp only [List.length_cons] at *; omega
        · exact ok.1
        · exact high
      · exact ih (y::ys) xs (by rw [Fits];exact ⟨h.1,by omega,h.2.2⟩) len ok.2 high
end Oscov.S54
