import ModelLeaf

/-! # Reflection of a labelled core and reversal of a right-rooted pendant extension -/

namespace Diameter102.Graph
open SimpleGraph Sum

variable {d a j l n k : ℕ}

/-- Reflect the path in its midpoint, and reverse the interior of the other arc. -/
def reflectLabel (d : ℕ) (hl : 2 ≤ l) (x : Fin (d+l)) : Fin (d+l) :=
  ⟨if x.val ≤ d then d-x.val else d+(d+l-x.val), by split <;> omega⟩

theorem reflectLabel_involutive (d : ℕ) (hl : 2 ≤ l) :
    Function.Involutive (reflectLabel d hl) := by
  intro x
  apply Fin.ext
  simp only [reflectLabel]
  split_ifs <;> omega

private theorem reflect_adj (ha : a+j ≤ d) (hl : 2 ≤ l) {x y : Fin (d+l)}
    (e : (model (d+l) d a j l).Adj x y) :
    (model (d+l) d (d-j-a) j l).Adj (reflectLabel d hl x) (reflectLabel d hl y) := by
  have hne := (reflectLabel_involutive d hl).injective.ne e.ne
  refine ⟨hne, ?_⟩
  rcases e.2 with h|h <;> [right; left]
  all_goals
    simp only [reflectLabel]
    rcases h with h|h|h|h|h
    · left
      split_ifs <;> omega
    · right; right; right; left
      split_ifs <;> omega
    · right; right; left
      split_ifs <;> omega
    · right; left
      split_ifs <;> omega
    · omega

/-- With no pendant vertices, reflection exchanges the two tails without changing
the lengths of the two arcs. It also covers coincident contacts. -/
def modelReflectIso (ha : a+j ≤ d) (hl : 2 ≤ l) :
    model (d+l) d a j l ≃g model (d+l) d (d-j-a) j l where
  toEquiv :=
    { toFun := reflectLabel d hl
      invFun := reflectLabel d hl
      left_inv := reflectLabel_involutive d hl
      right_inv := reflectLabel_involutive d hl }
  map_rel_iff' := by
    intro x y
    change (model (d+l) d (d-j-a) j l).Adj (reflectLabel d hl x) (reflectLabel d hl y) ↔
      (model (d+l) d a j l).Adj x y
    refine ⟨fun h ↦ ?_, reflect_adj ha hl⟩
    have e := reflect_adj (show d-j-a+j ≤ d by omega) hl h
    rw [show d-j-(d-j-a) = a by omega, reflectLabel_involutive d hl x,
      reflectLabel_involutive d hl y] at e
    exact e

theorem modelReflectIso_apply (ha : a+j ≤ d) (hl : 2 ≤ l) (x : Fin (d+l)) :
    modelReflectIso ha hl x = reflectLabel d hl x := rfl

theorem modelReflectIso_left (ha : a+j ≤ d) (hl : 2 ≤ l) :
    modelReflectIso ha hl ⟨a, by omega⟩ = ⟨d-j-a+j, by omega⟩ := by
  simp only [modelReflectIso_apply, reflectLabel, Fin.ext_iff]
  split <;> omega

theorem modelReflectIso_right (ha : a+j ≤ d) (hl : 2 ≤ l) :
    modelReflectIso ha hl ⟨a+j, by omega⟩ = ⟨d-j-a, by omega⟩ := by
  simp only [modelReflectIso_apply, reflectLabel, Fin.ext_iff]
  split <;> omega

/-- Transport equal numbers of pendant vertices along a rooted graph isomorphism. -/
def hangIsoOfRoot {V W : Type*} {G : SimpleGraph V} {F : SimpleGraph W}
    {x : V} {y : W} {m : ℕ} (e : G ≃g F) (hr : e x = y) (hk : k = m) :
    hang G x k ≃g hang F y m where
  toEquiv := Equiv.sumCongr e.toEquiv (finCongr hk)
  map_rel_iff' := by
    subst y
    rintro (u|i) (v|t)
    · exact e.map_adj_iff
    · exact e.injective.eq_iff
    · exact e.injective.eq_iff
    · exact Iff.rfl

/-- A right-contact extension becomes a left-contact extension under reflection. -/
def reflectHangIso (ha : a+j ≤ d) (hl : 2 ≤ l) (k : ℕ) :
    hang (model (d+l) d a j l) ⟨a+j, by omega⟩ k ≃g
      hang (model (d+l) d (d-j-a) j l) ⟨d-j-a, by omega⟩ k :=
  hangIsoOfRoot (modelReflectIso ha hl) (modelReflectIso_right ha hl) rfl

/-- A version with the final vertex count supplied independently of the leaf count. -/
def rightHangModelIso (ha : a+j ≤ d) (hl : 2 ≤ l) (hn : d+l+k = n) :
    hang (model (d+l) d a j l) ⟨a+j, by omega⟩ k ≃g model n d (d-j-a) j l :=
  (modelHangIso (by omega) hl (by omega)).symm.comp
    (hangIsoOfRoot (modelReflectIso ha hl) (modelReflectIso_right ha hl) (by omega))

/-- Counts through the old right contact now use the reflected left contact. -/
theorem H_reflect_right (ha : a+j ≤ d) (hl : 2 ≤ l) :
    H (model (d+l) d a j l) ⟨a+j, by omega⟩ =
      H (model (d+l) d (d-j-a) j l) ⟨d-j-a, by omega⟩ := by
  rw [H_iso (modelReflectIso ha hl), modelReflectIso_right]

/-- The extension isomorphism takes the hub to the left-contact label of the model. -/
theorem rightHangModelIso_root (ha : a+j ≤ d) (hl : 2 ≤ l) (hn : d+l+k = n) :
    rightHangModelIso ha hl hn (inl ⟨a+j, by omega⟩) = ⟨d-j-a, by omega⟩ := by
  change (modelHangIso (n := n) (by omega) hl (show d-j-a+j ≤ d by omega)).symm
    (inl (modelReflectIso ha hl ⟨a+j, by omega⟩)) = _
  rw [modelReflectIso_right, modelHangIso_symm_inl]

end Diameter102.Graph
