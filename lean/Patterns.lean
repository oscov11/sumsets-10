import Result53
namespace Oscov.S53
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem tripleA : repeats A = [(75,3)] := by decide +kernel
theorem tripleB : repeats B = [(21,3)] := by decide +kernel

theorem onlyPatterns : ∀ X ∈ catalog, pattern X = [3] ∨ pattern X = [2,2] := by
  native_decide

def census (n : Nat) :=
  (((winners n).filter fun X => pattern X == [3]).length,
   ((winners n).filter fun X => pattern X == [2,2]).length)

theorem breakdown : census 47 = (2,0) ∧ census 48 = (14,6) ∧
    census 49 = (42,30) ∧ census 50 = (134,124) := by native_decide

theorem rigidity (X : List Nat) (h : Legal 47 X) (p : score X = 53) :
    (X = A ∧ repeats X = [(75,3)]) ∨ (X = B ∧ repeats X = [(21,3)]) := by
  have m := (classify 47 (by decide) X h).2.mp p
  rw [sizes.1] at m
  simp at m
  rcases m with rfl|rfl
  · exact .inl ⟨rfl,tripleA⟩
  · exact .inr ⟨rfl,tripleB⟩
#print axioms tripleA
#print axioms tripleB
#print axioms breakdown
#print axioms rigidity

def E : List Nat := [1,2,5,13,26,31,32,41,46,48]

theorem hitE : score E = 53 ∧ pattern E = [2,2] := by decide +kernel

theorem firstDoubleDouble :
    (∃ X, Legal 48 X ∧ score X = 53 ∧ pattern X = [2,2]) ∧
    (∀ n, n < 48 → ∀ X, Legal n X → score X = 53 → pattern X ≠ [2,2]) := by
  refine ⟨⟨E,by simp [Legal,E,List.pairwise_cons],hitE⟩,?_⟩
  intro n hn X h s
  rcases rigidity X (weaken h (by omega)) s with q|q <;> simp [pattern,q.2]
#print axioms hitE
#print axioms firstDoubleDouble
end Oscov.S53
