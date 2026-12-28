import Leaf
import Target

/-! # Strict improvement when consolidating leaves

The base graph G is arbitrary. In particular, any trees or leaves at other
vertices may be retained in G throughout the comparison.
-/

open SimpleGraph Sum

namespace Diameter102

section Move

variable {V : Type*} (G : SimpleGraph V) (x y : V) (a b : ℕ)

/-- Rooted sets that also contain a second specified vertex. -/
abbrev Both := {s : Through G x // y ∈ s.val.val}

/-- Rooted sets that omit the second vertex. -/
abbrev Only := {s : Through G x // y ∉ s.val.val}

noncomputable def bothN : ℤ := Nat.card (Both G x y)
noncomputable def onlyN : ℤ := Nat.card (Only G x y)

def swapBoth : Both G x y ≃ Both G y x where
  toFun s := ⟨⟨s.val.val, s.property⟩, s.val.property⟩
  invFun s := ⟨⟨s.val.val, s.property⟩, s.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Demanding a second core vertex doesn't constrain the chosen leaves. -/
def bothEquiv : Both (hang G x a) (inl x) (inl y) ≃ Both G x y × Set (Fin a) where
  toFun s := (⟨(throughEquiv G x a s.val).1, s.property⟩, (throughEquiv G x a s.val).2)
  invFun s := ⟨(throughEquiv G x a).symm (s.1.val, s.2), s.1.property⟩
  left_inv s := Subtype.ext ((throughEquiv G x a).symm_apply_apply s.val)
  right_inv _ := rfl

private noncomputable def onlyMap (s : Only G y x) : Only (hang G x a) (inl y) (inl x) :=
  let v := avoidEquiv G x a (inl ⟨s.val.val, s.property⟩)
  ⟨⟨v.val, s.val.property⟩, v.property⟩

/-- Avoiding x while containing the old vertex y rules out all new leaves. -/
noncomputable def onlyEquiv : Only G y x ≃ Only (hang G x a) (inl y) (inl x) := by
  refine Equiv.ofBijective (onlyMap G x y a) ⟨?_, ?_⟩
  · intro s t e
    have h := congrArg (fun u ↦ u.val.val.val) e
    exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (inl ⁻¹' ·) h)))
  · intro t
    obtain ⟨s | i, e⟩ := (avoidEquiv G x a).surjective ⟨t.val.val, t.property⟩
    · have hy : inl y ∈ (avoidEquiv G x a (inl s)).val.val :=
        (congrArg (fun u ↦ u.val.val) e).symm ▸ t.val.property
      have h := congrArg Subtype.val e
      exact ⟨⟨⟨s.val, hy⟩, s.property⟩, Subtype.ext (Subtype.ext h)⟩
    · have hy : inl y ∈ (avoidEquiv G x a (inr i)).val.val :=
        (congrArg (fun u ↦ u.val.val) e).symm ▸ t.val.property
      change inl y ∈ ({inr i} : Set (V ⊕ Fin a)) at hy
      simp at hy

theorem bothN_comm : bothN G x y = bothN G y x :=
  congrArg Nat.cast (Nat.card_congr (swapBoth G x y))

theorem bothN_hang :
    bothN (hang G x a) (inl x) (inl y) = 2^a * bothN G x y := by
  have ht : Nat.card (Set (Fin a)) = 2^a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]
  unfold bothN
  rw [Nat.card_congr (bothEquiv G x y a), Nat.card_prod, ht, mul_comm]
  simp

theorem onlyN_hang :
    onlyN (hang G x a) (inl y) (inl x) = onlyN G y x :=
  congrArg Nat.cast (Nat.card_congr (onlyEquiv G x y a)).symm

variable [Finite V]

theorem onlyN_pos (hne : x ≠ y) : 0 < onlyN G x y := by
  have hs : (G.induce {x}).Connected :=
    (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, rfl⟩, fun _ ↦ Reachable.of_subsingleton⟩
  have : Nonempty (Only G x y) := ⟨⟨⟨⟨{x}, hs⟩, rfl⟩, hne.symm⟩⟩
  unfold onlyN
  exact_mod_cast (Nat.card_pos (α := Only G x y))

theorem H_split : H G x = bothN G x y + onlyN G x y := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (fun s : Through G x ↦ y ∈ s.val.val))
  rw [Nat.card_sum] at h
  unfold H bothN onlyN
  exact_mod_cast h.symm

theorem H_hang_other :
    H (hang G x a) (inl y) = 2^a * bothN G x y + onlyN G y x := by
  rw [H_split _ _ (inl x), bothN_comm, bothN_hang, onlyN_hang]

/-- Only the two terms with coefficients onlyN depend on how a+b leaves are split. -/
theorem N_two_hang :
    N (hang (hang G x a) (inl y) b) =
      N G + (2^(a+b) - 1) * bothN G x y - onlyN G x y - onlyN G y x + (a + b : ℕ) +
        (onlyN G x y * 2^a + onlyN G y x * 2^b) := by
  rw [N_hang, N_hang, H_hang_other, H_split G x y, pow_add]
  push_cast
  ring

/-- Consolidating at one of the two occupied roots strictly increases the true count. -/
theorem move_hang (hne : x ≠ y) (ha : 0 < a) (hb : 0 < b) :
    N (hang (hang G x a) (inl y) b) < N (hang G y (a+b)) ∨
    N (hang (hang G x a) (inl y) b) < N (hang G x (a+b)) := by
  have h := move_strict (onlyN G x y) (onlyN G y x) a b
    (onlyN_pos G x y hne) (onlyN_pos G y x hne.symm) ha hb
  rw [N_two_hang, N_hang, N_hang, H_split G y x, H_split G x y, bothN_comm G y x]
  rcases lt_max_iff.mp h with h | h
  · left
    linarith only [h]
  · right
    linarith only [h]

/-- If the original y-rooted family is larger (or tied), consolidation at y works. -/
theorem move_hang_to (hne : x ≠ y) (ha : 0 < a) (hb : 0 < b) (h : H G x ≤ H G y) :
    N (hang (hang G x a) (inl y) b) < N (hang G y (a+b)) := by
  rcases move_hang G x y a b hne ha hb with h' | h'
  · exact h'
  · refine lt_of_lt_of_le h' ?_
    rw [N_hang, N_hang]
    linarith only [mul_nonneg (gain_pos (a+b) (by omega)).le (sub_nonneg.mpr h)]

/-- At coincident roots there is equality, so distinctness above cannot be omitted. -/
theorem N_hang_same :
    N (hang (hang G x a) (inl x) b) = N (hang G x (a+b)) := by
  rw [N_hang, N_hang, H_hang, N_hang, pow_add]
  push_cast
  ring

end Move

variable {V : Type*} (G : SimpleGraph V) (x : V)

private theorem induced_image (s : Set V) (t : Set s) :
    ((G.induce s).induce t).Connected ↔ (G.induce (Subtype.val '' t)).Connected :=
  let e : (G.induce s).induce t ≃g G.induce (Subtype.val '' t) :=
    { toEquiv := Equiv.Set.image Subtype.val t Subtype.val_injective
      map_rel_iff' := Iff.rfl }
  e.connected_iff

/-- Viewing a set in the vertex-deleted graph as a set in the original graph. -/
def avoidDeleteEquiv : CSets (G.induce {x}ᶜ) ≃ Avoid G x where
  toFun t := ⟨⟨Subtype.val '' t.val, (induced_image G _ _).mp t.property⟩, by
    rintro ⟨w, _, e⟩
    exact w.property (show w.val = x from e)⟩
  invFun s := ⟨Subtype.val ⁻¹' s.val.val, (induced_image G _ _).mpr (by
    have h : s.val.val ⊆ Set.range (Subtype.val : ({x}ᶜ : Set V) → V) :=
      fun u hu ↦ ⟨⟨u, fun e : u = x ↦ s.property (e ▸ hu)⟩, rfl⟩
    rw [Set.image_preimage_eq_of_subset h]
    exact s.val.property)⟩
  left_inv t := Subtype.ext (Set.preimage_image_eq _ Subtype.val_injective)
  right_inv s := Subtype.ext (Subtype.ext (Set.image_preimage_eq_of_subset
    (fun u hu ↦ ⟨⟨u, fun e : u = x ↦ s.property (e ▸ hu)⟩, rfl⟩)))

theorem H_eq_delete [Finite V] : H G x = N G - N (G.induce {x}ᶜ) := by
  rw [count_split G x, ← Nat.card_congr (avoidDeleteEquiv G x)]
  unfold N
  ring

end Diameter102

namespace Diameter102.Graph

variable {V : Type} [Finite V] (G : SimpleGraph V) (x y : V) (a b : ℕ)

/-- Target.count uses precisely the same induced sets. -/
theorem N_eq_count : N G = (count G : ℤ) := rfl

theorem H_eq_count : H G x = (count G : ℤ) - (count (G.induce {x}ᶜ) : ℤ) :=
  H_eq_delete G x

theorem count_hang : (count (hang G x a) : ℤ) =
    (count (G.induce {x}ᶜ) : ℤ) + 2^a * ((count G : ℤ) - (count (G.induce {x}ᶜ) : ℤ)) + a := by
  rw [← N_eq_count, N_hang, H_eq_count, N_eq_count]
  ring

theorem move_count (hne : x ≠ y) (ha : 0 < a) (hb : 0 < b) :
    count (hang (hang G x a) (inl y) b) < count (hang G y (a+b)) ∨
    count (hang (hang G x a) (inl y) b) < count (hang G x (a+b)) := by
  simpa only [N_eq_count, Nat.cast_lt] using move_hang G x y a b hne ha hb

end Diameter102.Graph
