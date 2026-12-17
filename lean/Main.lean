import Upper
import Lower
import Patterns
import Result54

/- The two classifications use one notion of membership, score and admissibility.
   All endpoints count the integer positions in [1,n]. -/
namespace Oscov

def bound (n : Nat) : Nat :=
  if n ≤ 39 then 51 else if n ≤ 46 then 52 else if n ≤ 50 then 53 else 54

theorem interval (n : Nat) (lo : 31 ≤ n) (hi : n ≤ 54) : Exact n (bound n) := by
  unfold bound
  split
  · exact S53.exactLow n lo (by omega)
  split
  · exact S53.exactMid n (by omega) (by omega)
  split
  · exact S53.exactHigh n (by omega) (by omega)
  · exact S54.plateau54 n (by omega) hi

theorem bound_unordered (n : Nat) (lo : 31 ≤ n) (hi : n ≤ 54)
    (X : List Nat) (size : X.length = 10) (distinct : X.Nodup)
    (bounds : ∀ x ∈ X, 1 ≤ x ∧ x ≤ n) : score X ≤ bound n := by
  obtain ⟨Y, perm, legal⟩ := sort_legal n X size distinct bounds
  rw [← order_free perm]
  exact (interval n lo hi).2 Y legal

def First (n v : Nat) : Prop :=
  (∃ X, Legal n X ∧ score X = v) ∧ (∀ m, m < n → ∀ X, Legal m X → score X < v)

theorem thresholds : First 40 52 ∧ First 47 53 ∧ First 51 54 := by
  refine ⟨⟨(S53.exactMid 40 (by decide) (by decide)).1, ?_⟩,
          ⟨(S53.exactHigh 47 (by decide) (by decide)).1, ?_⟩,
          ⟨S54.first54.1, ?_⟩⟩
  · intro m hm X h
    have := (S53.exactLow 39 (by decide) (by decide)).2 X (weaken h (by omega))
    omega
  · intro m hm X h
    have := (S53.exactMid 46 (by decide) (by decide)).2 X (weaken h (by omega))
    omega
  · intro m hm X h
    have := S54.first54.2 m hm X h
    omega

theorem two_threshold_pairs :
    (∀ X, Legal 47 X → (score X = 53 ↔ X = A ∨ X = B)) ∧
    (∀ X, Legal 51 X → (score X = 54 ↔ X = S54.F ∨ X = S54.G)) ∧
    (A.map (fun x => 48-x)).reverse = B ∧
    (S54.F.map (fun x => 52-x)).reverse = S54.G := by
  refine ⟨?_, S54.onlyTwo, examples.2.2.2, S54.reflected⟩
  intro X h
  have p := (S53.classify 47 (by decide) X h).2
  rw [S53.sizes.1] at p
  simpa using p

#print axioms mem_sumset
#print axioms nodup_sumset
#print axioms sync
#print axioms translate_score
#print axioms growth
#print axioms interval
#print axioms bound_unordered
#print axioms thresholds
#print axioms two_threshold_pairs
#print axioms S53.firstDoubleDouble
#print axioms S54.firstAP

-- Values below n=10 are irrelevant. The domain of the column is n >= 10.
def s10 (n : Nat) : Nat :=
  if n ≤ 30 then smallBound n else if n ≤ 54 then bound n
  else if n = 55 then 54 else 55

theorem column (n : Nat) (lo : 10 ≤ n) : Exact n (s10 n) := by
  unfold s10
  split
  · exact lower n lo (by omega)
  split
  · exact interval n (by omega) (by omega)
  split
  · have eq : n = 55 := by omega
    subst n
    exact upper55
  · exact saturated n (by omega)

theorem complete_column (n : Nat) (lo : 10 ≤ n) :
    (∃ X : List Nat, X.length = 10 ∧ X.Nodup ∧ (∀ x ∈ X, 1 ≤ x ∧ x ≤ n) ∧ score X = s10 n) ∧
    (∀ X : List Nat, X.length = 10 → X.Nodup → (∀ x ∈ X, 1 ≤ x ∧ x ≤ n) → score X ≤ s10 n) := by
  obtain ⟨⟨Y,hY,eq⟩,upper⟩ := column n lo
  have nd : Y.Nodup := hY.2.1.imp (by intro a b h; exact Nat.ne_of_lt h)
  refine ⟨⟨Y,hY.1,nd,hY.2.2,eq⟩,?_⟩
  intro X len nodup bounds
  obtain ⟨Z,p,hZ⟩ := sort_legal n X len nodup bounds
  rw [← order_free p]
  exact upper Z hZ

#print axioms column
#print axioms complete_column
end Oscov
