import Proof

namespace Oscov

theorem length_sub {L M : List Nat} (h : L.Nodup) (hs : L ⊆ M) :
    L.length ≤ M.length := by
  induction L generalizing M with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at h
    have hm : a ∈ M := hs (by simp)
    have sub : L ⊆ M.erase a := by
      intro b hb
      have ne : b ≠ a := by intro e; subst b; exact h.1 hb
      exact (List.mem_erase_of_ne ne).mpr (hs (by simp [hb]))
    have eq := (List.perm_cons_erase hm).length_eq
    have := ih h.2 sub
    rw [List.length_cons] at eq ⊢
    omega

theorem monotone {L M : List Nat} (h : L ⊆ M) : score L ≤ score M := by
  apply length_sub (nodup_sumset L)
  intro z hz
  obtain ⟨x,hx,y,hy,e⟩ := (mem_sumset z L).mp hz
  exact (mem_sumset z M).mpr ⟨x,h hx,y,h hy,e⟩

theorem order_free {L M : List Nat} (p : L.Perm M) : score L = score M :=
  Nat.le_antisymm (monotone (fun _ hz => p.mem_iff.mp hz))
                 (monotone (fun _ hz => p.mem_iff.mpr hz))

theorem sort_legal (n : Nat) (X : List Nat) (size : X.length = 10) (distinct : X.Nodup)
    (bounds : ∀ x ∈ X, 1 ≤ x ∧ x ≤ n) :
    ∃ Y, Y.Perm X ∧ Legal n Y := by
  let le := fun (x y : Nat) => decide (x ≤ y)
  let Y := X.mergeSort le
  have p : Y.Perm X := List.mergeSort_perm X le
  have ord : Y.Pairwise (· < ·) := by
    have s := List.sorted_mergeSort (le:=le)
      (by intros; simp [le] at *; omega) (by intros; simp [le]; omega) X
    exact (s.and (p.symm.nodup distinct)).imp (by
      intro a b h
      simp [le] at h
      omega)
  exact ⟨Y, p, ⟨p.length_eq.trans size,ord,fun x hx => bounds x (p.mem_iff.mp hx)⟩⟩
end Oscov

namespace Oscov

def C : List Nat := [1,3,4,9,21,26,27,29,36,40]

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem hitC : score C = 52 := by decide +kernel

end Oscov
