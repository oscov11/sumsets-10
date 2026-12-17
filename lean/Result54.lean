import Common
import Exhaust54
import Sound54
namespace Oscov.S54
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192


def winners (n : Nat) := catalog.filter fun X => X.all (fun x => decide (x ≤ n))

theorem closure : ∀ X ∈ catalog, 1 ∉ X → X.map Nat.pred ∈ catalog := by native_decide
theorem valid : ∀ X ∈ catalog, Legal 54 X ∧ score X = 54 := by
  unfold Legal
  native_decide

theorem uniqueRows : catalog.Nodup := by native_decide
def F : List Nat := [1,2,5,13,19,29,42,44,49,51]
def G : List Nat := [1,3,8,10,23,33,39,47,50,51]

theorem sizes : winners 50 = [] ∧ winners 51 = [F,G] ∧ (winners 52).length = 6 ∧
    (winners 53).length = 14 ∧ (winners 54).length = 36 := by decide +kernel

theorem hitF : score F = 54 := by decide +kernel
theorem hitG : score G = 54 := by decide +kernel
theorem reflected : (F.map (fun x => 52-x)).reverse = G := by decide +kernel

theorem covered (computed : check 53 9 [54] (accum [54]) = true)
    (fuel y : Nat) (ys : List Nat) (h : Legal 54 (ys.reverse ++ [y]))
    (hi : 54 ≤ score (ys.reverse ++ [y])) (enough : 54 ≤ fuel + y) :
    ys.reverse ++ [y] ∈ catalog := by
  have top := h.2.2 y (by simp)
  by_cases endpt : y = 54
  · subst y
    have order : (54::ys).Pairwise (· > ·) := by
      have u := List.pairwise_reverse.mpr (show (ys.reverse ++ [54]).Pairwise (fun a b => b > a) from h.2.1)
      simpa using u
    have f := to_fits (b := 54) order (by
      intro x hx
      exact h.2.2 x (by simp at hx ⊢; exact hx.symm))
    rw [Fits] at f
    have l : ys.length = 9 := by have := h.1; simp at this; omega
    exact sound 53 ys [54] f.2.2 (by simp [l]) (by rw [l]; exact computed) hi
  cases fuel with
  | zero => omega
  | succ k =>
    let X := ys.reverse ++ [y]
    have ord := List.pairwise_append.mp h.2.1
    have up : Legal 54 (X.map Nat.succ) := by
      refine ⟨by simpa [X] using h.1, List.pairwise_map.mpr (h.2.1.imp (by intros; omega)), ?_⟩
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      rcases List.mem_append.mp ha with m|m
      · have := ord.2.2 a m y (by simp); omega
      · simp at m; omega
    have lifted : 54 ≤ score (X.map Nat.succ) := Nat.le_trans hi (shift_score X)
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
theorem classify (n : Nat) (hi : n ≤ 54) (X : List Nat) (h : Legal n X) :
    score X ≤ 54 ∧ (score X = 54 ↔ X ∈ winners n) := by
  have large (p : 54 ≤ score X) : X ∈ winners n := by
    obtain ⟨ys,y,rfl⟩ := splitLast h.1
    exact List.mem_filter.mpr ⟨covered computation 54 y ys (weaken h hi) p (by omega),
      List.all_eq_true.mpr (fun x hx => decide_eq_true (h.2.2 x hx).2)⟩
  have back (m : X ∈ winners n) := (valid X (List.mem_filter.mp m).1).2
  exact ⟨by by_cases p : 54 ≤ score X
            · exact Nat.le_of_eq (back (large p))
            · omega,fun e => large (by omega),back⟩

theorem complete (n : Nat) (hi : n ≤ 54) :
    (winners n).Nodup ∧ ∀ X, X ∈ winners n ↔ Legal n X ∧ score X = 54 := by
  refine ⟨List.filter_sublist.nodup uniqueRows,?_⟩
  intro X
  constructor
  · intro hx
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    have q := valid X a
    exact ⟨⟨q.1.1,q.1.2.1,fun x m => ⟨(q.1.2.2 x m).1,
      of_decide_eq_true (List.all_eq_true.mp b x m)⟩⟩,q.2⟩
  · exact fun h => (classify n hi X h.1).2.mp h.2

theorem anyOrder (n : Nat) (hi : n ≤ 54) (X : List Nat) (size : X.length = 10)
    (distinct : X.Nodup) (bounds : ∀ x ∈ X, 1 ≤ x ∧ x ≤ n) :
    score X ≤ 54 ∧ (score X = 54 ↔ ∃ Y ∈ winners n, X.Perm Y) := by
  obtain ⟨Y,p,h⟩ := sort_legal n X size distinct bounds
  have r := classify n hi Y h
  rw [order_free p] at r
  refine ⟨r.1,fun e => ⟨Y,r.2.mp e,p.symm⟩,?_⟩
  rintro ⟨Z,m,q⟩
  exact (order_free q).trans (((complete n hi).2 Z).mp m).2
theorem smaller (n : Nat) (lt : n < 51) (X : List Nat) (h : Legal n X) : score X ≤ 53 := by
  have p := classify 50 (by decide) X (weaken h (by omega))
  rw [sizes.1] at p
  have ne : score X ≠ 54 := fun eq => List.not_mem_nil (p.2.mp eq)
  omega

theorem previous (n : Nat) (lo : 47 ≤ n) (hi : n < 51) : Exact n 53 :=
  ⟨⟨A,weaken examples.1 lo,hitA⟩,smaller n hi⟩

theorem first54 : (∃ X, Legal 51 X ∧ score X = 54) ∧
    (∀ n, n < 51 → ∀ X, Legal n X → score X ≤ 53) :=
  ⟨⟨F,by simp [Legal,F,List.pairwise_cons],hitF⟩,smaller⟩

theorem plateau54 (n : Nat) (lo : 51 ≤ n) (hi : n ≤ 54) : Exact n 54 :=
  ⟨⟨F,weaken (by simp [Legal,F,List.pairwise_cons]) lo,hitF⟩,fun X h => (classify n hi X h).1⟩

theorem onlyTwo (X : List Nat) (h : Legal 51 X) :
    score X = 54 ↔ X = F ∨ X = G := by
  have p := (classify 51 (by decide) X h).2
  rw [sizes.2.1] at p
  simpa using p

theorem doubleF : repeats F = [(93,2)] := by decide +kernel
theorem doubleG : repeats G = [(11,2)] := by decide +kernel

def AP (X : List Nat) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, ∃ z ∈ X, x < y ∧ y < z ∧ x+z = y+y

def H : List Nat := [1,3,5,10,25,26,38,44,52,55]
theorem hitH : score H = 54 ∧ repeats H = [(6,2)] := by decide +kernel

theorem noAP : ∀ X ∈ catalog, ¬ AP X := by
  unfold AP
  native_decide

theorem firstAP :
    (∃ X, Legal 55 X ∧ score X = 54 ∧ AP X) ∧
    (∀ n, n < 55 → ∀ X, Legal n X → score X = 54 → ¬ AP X) := by
  refine ⟨⟨H,by simp [Legal,H,List.pairwise_cons],hitH.1,
     ⟨1,by decide,3,by decide,5,by decide,by decide⟩⟩,?_⟩
  intro n hn X h eq
  have m := (classify n (by omega) X h).2.mp eq
  exact noAP X (List.mem_filter.mp m).1

#print axioms first54
#print axioms onlyTwo
#print axioms previous
#print axioms plateau54
#print axioms sizes
#print axioms complete
#print axioms anyOrder
#print axioms hitF
#print axioms hitG
#print axioms doubleF
#print axioms doubleG
#print axioms reflected
#print axioms hitH
#print axioms firstAP
end Oscov.S54
