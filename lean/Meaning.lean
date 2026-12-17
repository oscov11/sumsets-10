import Search
namespace Oscov

-- A specification without bit masks.
def put (v : Nat) (l : List Nat) := if v ∈ l then l else v :: l

def row (x : Nat) (ys l : List Nat) : List Nat :=
  match ys with
  | [] => l
  | y::us => row x us (put (x+y) l)

def sumset : List Nat → List Nat
  | [] => []
  | x::xs => row x (x::xs) (sumset xs)

def score (l : List Nat) := (sumset l).length

theorem mem_put (v z : Nat) (l : List Nat) : z ∈ put v l ↔ z ∈ l ∨ v = z := by
  by_cases h : v ∈ l
  · rw [put, if_pos h]
    constructor
    · exact Or.inl
    · rintro (m | rfl)
      · exact m
      · exact h
  · rw [put, if_neg h, List.mem_cons, eq_comm, or_comm]

theorem mem_row (z x : Nat) (ys l : List Nat) :
    z ∈ row x ys l ↔ z ∈ l ∨ ∃ y ∈ ys, x+y = z := by
  induction ys generalizing l with
  | nil => simp [row]
  | cons y ys ih =>
    rw [row, ih, mem_put]
    simp [or_assoc]

theorem mem_sumset (z : Nat) (xs : List Nat) :
    z ∈ sumset xs ↔ ∃ u ∈ xs, ∃ v ∈ xs, u+v=z := by
  induction xs with
  | nil => simp [sumset]
  | cons x xs ih =>
    rw [sumset, mem_row, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (⟨u,hu,v,hv,e⟩|⟨v,hv,e⟩)
      · exact ⟨u,.inr hu,v,.inr hv,e⟩
      · exact ⟨x,.inl rfl,v,hv,e⟩
    · rintro ⟨u,hu,v,hv,e⟩
      rcases hu with rfl|hu
      · exact .inr ⟨v,hv,e⟩
      rcases hv with rfl|hv
      · exact .inr ⟨u,.inr hu,by omega⟩
      exact .inl ⟨u,hu,v,hv,e⟩

theorem nodup_row (x : Nat) (ys l : List Nat) (h : l.Nodup) : (row x ys l).Nodup := by
  induction ys generalizing l with
  | nil => exact h
  | cons y ys ih =>
    rw [row]
    apply ih
    unfold put
    split <;> simp_all

theorem nodup_sumset (l : List Nat) : (sumset l).Nodup := by
  induction l with
  | nil => simp [sumset]
  | cons x xs ih => exact nodup_row x (x::xs) _ ih

def seen (s : Acc) (v : Nat) : Bool :=
  if v < 48 then s.lo.testBit v else s.hi.testBit (v-48)

theorem bit (x y : Nat) : (1 <<< x : Nat).testBit y = true ↔ x=y := by
  simp [Nat.testBit_shiftLeft, Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

theorem seen_ins (v z : Nat) (s : Acc) :
    seen (insertSum v s) z = true ↔ seen s z = true ∨ v=z := by
  by_cases e : v=z
  · subst z
    unfold insertSum seen
    split <;> split <;> simp_all [Nat.testBit_or,bit]
  by_cases hv : v<48 <;> by_cases hz : z<48 <;>
    by_cases t : s.lo.testBit v = true <;> by_cases u : s.hi.testBit (v-48) = true <;>
    simp [seen,insertSum,hv,hz,e,t,u,Nat.testBit_or,Nat.testBit_one_eq_true_iff_self_eq_zero] <;> omega

def Sync (s : Acc) (l : List Nat) : Prop :=
  s.count = l.length ∧ ∀ z, seen s z = true ↔ z ∈ l

theorem sync_ins {s l} (h : Sync s l) (v : Nat) : Sync (insertSum v s) (put v l) := by
  constructor
  · have a := h.1
    have b := h.2 v
    unfold seen at b
    unfold insertSum put
    split <;> split <;> split <;> simp_all
  · intro z
    rw [seen_ins, h.2, mem_put]

theorem sync_row {s l} (h : Sync s l) (x : Nat) (ys : List Nat) :
    Sync (addRow x ys s) (row x ys l) := by
  induction ys generalizing l s with
  | nil => exact h
  | cons y ys ih => exact ih (sync_ins h (x+y))

theorem sync (l : List Nat) : Sync (accum l) (sumset l) := by
  induction l with
  | nil =>
    constructor
    · rfl
    · intro z; simp [seen,accum,sumset]
  | cons x xs ih => exact sync_row ih x (x::xs)
end Oscov
