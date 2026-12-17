import AnyOrder
namespace Oscov

-- Translation by a nonnegative integer preserves the score exactly.
theorem translate_score (X : List Nat) (k : Nat) :
    score X = score (X.map (fun x => x+k)) := by
  let L := (sumset X).map (fun x => x + (k+k))
  let Y := X.map (fun x => x+k)
  have no : L.Nodup := by
    unfold L List.Nodup
    rw [List.pairwise_map]
    exact (nodup_sumset X).imp (by intro a b h; simp [h])
  have sub : L ⊆ sumset Y := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := (mem_sumset s X).mp hs
    exact (mem_sumset _ _).mpr ⟨x+k,List.mem_map.mpr ⟨x,hx,rfl⟩,
      y+k,List.mem_map.mpr ⟨y,hy,rfl⟩,by omega⟩
  have rev : sumset Y ⊆ L := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_sumset z Y).mp hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact List.mem_map.mpr ⟨x+y, (mem_sumset _ X).mpr ⟨x,hx,y,hy,rfl⟩, by omega⟩
  have eq := Nat.le_antisymm (length_sub no sub) (length_sub (nodup_sumset Y) rev)
  simpa [L,Y,score] using eq

theorem shift_score (X : List Nat) : score X ≤ score (X.map Nat.succ) :=
  Nat.le_of_eq (translate_score X 1)

theorem splitLast {X : List Nat} (h : X.length = 10) :
    ∃ (ys : List Nat) (y : Nat), X = ys.reverse ++ [y] := by
  have p := List.reverse_reverse X
  cases e : X.reverse with
  | nil =>
    have q : X.reverse.length = 10 := by simpa using h
    simp [e] at q
  | cons y ys => exact ⟨ys,y,by rw [← p,e,List.reverse_cons]⟩

theorem weaken {n m : Nat} {X : List Nat} (h : Legal n X) (p : n ≤ m) : Legal m X :=
  ⟨h.1,h.2.1,fun x hx => ⟨(h.2.2 x hx).1,Nat.le_trans (h.2.2 x hx).2 p⟩⟩

def Exact (n v : Nat) := (∃ X, Legal n X ∧ score X = v) ∧
  (∀ X, Legal n X → score X ≤ v)

-- Each unordered pair of positions including the diagonal, once.
def pairs : List Nat → List Nat
  | [] => []
  | x :: xs => ((x::xs).map (fun y => x+y)) ++ pairs xs

def repeats (X : List Nat) : List (Nat × Nat) :=
  ((sumset X).map fun s => (s,(pairs X).count s)).filter fun p => decide (1 < p.2)

def pattern (X : List Nat) := (repeats X).map Prod.snd

end Oscov
