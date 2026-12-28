import ConnectedTails

namespace Diameter102.Cycle

open SimpleGraph
variable {g : ℕ}

def kernel (x : Fin g) (L R : ℕ) :=
  addTail (addTail (circle g) (first x) L) (.inl x) R

theorem kernel_sets (x : Fin g) (L R : ℕ) :
    connSets (kernel x L R) = family x L R := by
  have h : connSets (circle g) = arcs g := Set.ext fun t => circle_iff x.pos t
  rw [kernel, addTail_connSets, addTail_connSets, h]
  rfl

theorem kernel_count (j l L R : ℕ) (hl : 0 < l) :
    8 * (Graph.count (kernel (⟨j, by omega⟩ : Fin (j+l)) L R) : ℤ) =
      core (↑L + j + R) l j L := by
  let x : Fin (j+l) := ⟨j, by omega⟩
  change 8 * (Nat.card (connSets (kernel x L R)) : ℤ) = _
  rw [Nat.card_coe_set_eq, kernel_sets]
  exact family_core_arcs j l L R hl

theorem kernel_hub (x : Fin g) (L R : ℕ) :
    8 * ({t ∈ connSets (kernel x L R) | Sum.inl (.inl (first x)) ∈ t}.ncard : ℤ) =
      hub (↑L + x.val + R) (↑g - x.val) x.val L := by
  rw [kernel_sets]
  exact family_hub x L R
end Diameter102.Cycle
