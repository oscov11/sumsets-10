import Common
import Exhaust53
import Sound53
import Low
namespace Oscov.S53
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


def winners (n : Nat) := catalog.filter fun X => X.all (fun x => decide (x ≤ n))

theorem closure : ∀ X ∈ catalog, 1 ∉ X → X.map Nat.pred ∈ catalog := by native_decide
theorem valid : ∀ X ∈ catalog, Legal 50 X ∧ score X = 53 := by
  unfold Legal
  native_decide

theorem uniqueRows : catalog.Nodup := by native_decide
theorem sizes : winners 47 = [A,B] ∧ (winners 48).length = 20 ∧
    (winners 49).length = 72 ∧ (winners 50).length = 258 := by decide +kernel

theorem covered (computed : check 49 9 [50] (accum [50]) = true)
    (fuel y : Nat) (ys : List Nat) (h : Legal 50 (ys.reverse ++ [y]))
    (hi : 53 ≤ score (ys.reverse ++ [y])) (enough : 50 ≤ fuel + y) :
    ys.reverse ++ [y] ∈ catalog := by
  have top := h.2.2 y (by simp)
  by_cases endpt : y = 50
  · subst y
    have order : (50::ys).Pairwise (· > ·) := by
      have u := List.pairwise_reverse.mpr (show (ys.reverse ++ [50]).Pairwise (fun a b => b > a) from h.2.1)
      simpa using u
    have f := to_fits (b := 50) order (by
      intro x hx
      exact h.2.2 x (by simp at hx ⊢; exact hx.symm))
    rw [Fits] at f
    have l : ys.length = 9 := by have := h.1; simp at this; omega
    exact sound 49 ys [50] f.2.2 (by simp [l]) (by rw [l]; exact computed) hi
  cases fuel with
  | zero => omega
  | succ k =>
    let X := ys.reverse ++ [y]
    have ord := List.pairwise_append.mp h.2.1
    have up : Legal 50 (X.map Nat.succ) := by
      refine ⟨by simpa [X] using h.1, List.pairwise_map.mpr (h.2.1.imp (by intros; omega)), ?_⟩
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      rcases List.mem_append.mp ha with m|m
      · have := ord.2.2 a m y (by simp); omega
      · simp at m; omega
    have lifted : 53 ≤ score (X.map Nat.succ) := Nat.le_trans hi (shift_score X)
    simp only [X,List.map_append,List.map_reverse,List.map_cons,List.map_nil] at up lifted
    have win := covered computed k (y+1) (ys.map Nat.succ) up lifted (by omega)
    have mem : X.map Nat.succ ∈ catalog := by simpa [X] using win
    have back := closure _ mem (by
      intro bad
      obtain ⟨a,ha,e⟩ := List.mem_map.mp bad
      have := h.2.2 a ha
      omega)
    simpa [List.map_map,Function.comp_def,X] using back
termination_by fuel
theorem sound39 (b : Nat) (ys xs : List Nat)
    (h : Fits b ys) (len : ys.length + xs.length = 10)
    (ok : small b ys.length xs (accum xs) = true)
    (high : 52 ≤ score (ys.reverse ++ xs)) :
    False := by
  induction b generalizing ys xs with
  | zero =>
    have v : ys = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (fits_len h))
    subst ys
    rw [small] at ok
    simp at ok
    have g : (accum xs).count = score xs := (sync xs).1
    simp at high ⊢
    unfold tri at ok
    simp [g,show ¬ score xs + 3 < 55 by omega] at ok
  | succ b ih =>
    have t := growth ys xs
    rw [len] at t
    have g : (accum xs).count = score xs := (sync xs).1
    have e : 10 - ys.length = xs.length := by omega
    have nonprune : ¬ (accum xs).count + 3 < tri (10-ys.length) := by
      rw [g,e]; change score (ys.reverse ++ xs) + tri xs.length ≤ score xs + 55 at t
      omega
    rw [small, if_neg nonprune] at ok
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
theorem avoid (computed : small 38 9 [39] (accum [39]) = true)
    (fuel y : Nat) (ys : List Nat) (h : Legal 39 (ys.reverse ++ [y]))
    (hi : 52 ≤ score (ys.reverse ++ [y])) (enough : 39 ≤ fuel + y) :
    False := by
  have top := h.2.2 y (by simp)
  by_cases endpt : y = 39
  · subst y
    have order : (39::ys).Pairwise (· > ·) := by
      have u := List.pairwise_reverse.mpr (show (ys.reverse ++ [39]).Pairwise (fun a b => b > a) from h.2.1)
      simpa using u
    have f := to_fits (b := 39) order (by
      intro x hx
      exact h.2.2 x (by simp at hx ⊢; exact hx.symm))
    rw [Fits] at f
    have l : ys.length = 9 := by have := h.1; simp at this; omega
    exact sound39 38 ys [39] f.2.2 (by simp [l]) (by rw [l]; exact computed) hi
  cases fuel with
  | zero => omega
  | succ k =>
    let X := ys.reverse ++ [y]
    have ord := List.pairwise_append.mp h.2.1
    have up : Legal 39 (X.map Nat.succ) := by
      refine ⟨by simpa [X] using h.1, List.pairwise_map.mpr (h.2.1.imp (by intros; omega)), ?_⟩
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      rcases List.mem_append.mp ha with m|m
      · have := ord.2.2 a m y (by simp); omega
      · simp at m; omega
    have lifted : 52 ≤ score (X.map Nat.succ) := Nat.le_trans hi (shift_score X)
    simp only [X,List.map_append,List.map_reverse,List.map_cons,List.map_nil] at up lifted
    have win := avoid computed k (y+1) (ys.map Nat.succ) up lifted (by omega)
    exact win
termination_by fuel

def D : List Nat := [1,2,4,9,13,19,23,28,30,31]
theorem hitD : score D = 51 := by decide +kernel

theorem exactLow (n : Nat) (lo : 31 ≤ n) (hi : n ≤ 39) : Exact n 51 := by
  refine ⟨⟨D,weaken (by simp [Legal,D,List.pairwise_cons]) lo, hitD⟩,?_⟩
  intro X h
  obtain ⟨ys,y,rfl⟩ := splitLast h.1
  by_cases a : 52 ≤ score (ys.reverse ++ [y])
  · exact False.elim (avoid below 39 y ys (weaken h hi) a (by omega))
  · omega

theorem classify (n : Nat) (hi : n ≤ 50) (X : List Nat) (h : Legal n X) :
    score X ≤ 53 ∧ (score X = 53 ↔ X ∈ winners n) := by
  have large (p : 53 ≤ score X) : X ∈ winners n := by
    obtain ⟨ys,y,rfl⟩ := splitLast h.1
    exact List.mem_filter.mpr ⟨covered computation 50 y ys (weaken h hi) p (by omega),
      List.all_eq_true.mpr (fun x hx => decide_eq_true (h.2.2 x hx).2)⟩
  have back (m : X ∈ winners n) := (valid X (List.mem_filter.mp m).1).2
  exact ⟨by by_cases p : 53 ≤ score X
            · exact Nat.le_of_eq (back (large p))
            · omega,fun e => large (by omega),back⟩

theorem complete (n : Nat) (hi : n ≤ 50) :
    (winners n).Nodup ∧ ∀ X, X ∈ winners n ↔ Legal n X ∧ score X = 53 := by
  refine ⟨List.filter_sublist.nodup uniqueRows,?_⟩
  intro X
  constructor
  · intro hx
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    have q := valid X a
    exact ⟨⟨q.1.1,q.1.2.1,fun x m => ⟨(q.1.2.2 x m).1,
      of_decide_eq_true (List.all_eq_true.mp b x m)⟩⟩,q.2⟩
  · exact fun h => (classify n hi X h.1).2.mp h.2

theorem exactMid (n : Nat) (lo : 40 ≤ n) (hi : n ≤ 46) : Exact n 52 := by
  refine ⟨⟨C,weaken (by simp [Legal,C,List.pairwise_cons]) lo, hitC⟩,?_⟩
  intro X h
  have p := classify 47 (by decide) X (weaken h (by omega))
  have ne : score X ≠ 53 := by
    intro he
    have m := p.2.mp he
    rw [sizes.1] at m
    simp at m
    have b : 47 ∈ X := by rcases m with rfl|rfl <;> decide
    have := (h.2.2 47 b).2
    omega
  omega

theorem exactHigh (n : Nat) (lo : 47 ≤ n) (hi : n ≤ 50) : Exact n 53 :=
  ⟨⟨A,weaken examples.1 lo,hitA⟩,fun X h => (classify n hi X h).1⟩

theorem anyOrder (n : Nat) (hi : n ≤ 50) (X : List Nat) (size : X.length = 10)
    (distinct : X.Nodup) (bounds : ∀ x ∈ X, 1 ≤ x ∧ x ≤ n) :
    score X ≤ 53 ∧ (score X = 53 ↔ ∃ Y ∈ winners n, X.Perm Y) := by
  obtain ⟨Y,p,h⟩ := sort_legal n X size distinct bounds
  have r := classify n hi Y h
  rw [order_free p] at r
  refine ⟨r.1,fun e => ⟨Y,r.2.mp e,p.symm⟩,?_⟩
  rintro ⟨Z,m,q⟩
  exact (order_free q).trans (((complete n hi).2 Z).mp m).2
#print axioms hitD
#print axioms hitC
#print axioms hitA
#print axioms exactLow
#print axioms exactMid
#print axioms exactHigh
#print axioms anyOrder
#print axioms complete
#print axioms sizes
end Oscov.S53
