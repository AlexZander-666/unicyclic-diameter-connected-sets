import CountBridge
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finite.Sum

/-! # Connected induced vertex sets under pendant extensions

Sets are counted once, including singletons. No connectivity, diameter or cycle
hypothesis on the original graph is needed for the counting identity.
-/

open SimpleGraph Sum

namespace Diameter102

variable {V : Type*} (G : SimpleGraph V) (r : V) (k : ℕ)

/-- Connectedness of an induced simple graph already requires a nonempty vertex type. -/
abbrev CSets := {s : Set V // (G.induce s).Connected}

abbrev Through := {s : CSets G // r ∈ s.val}
abbrev Avoid := {s : CSets G // r ∉ s.val}

noncomputable def N : ℤ := Nat.card (CSets G)
noncomputable def H : ℤ := Nat.card (Through G r)

/-- Attach k distinct leaves to r, retaining exactly the original edges on V. -/
def hang : SimpleGraph (V ⊕ Fin k) where
  Adj
    | inl x, inl y => G.Adj x y
    | inl x, inr _ => x = r
    | inr _, inl y => y = r
    | inr _, inr _ => False
  symm := ⟨fun {x y} ↦ by cases x <;> cases y; exacts [Adj.symm, id, id, id]⟩
  loopless := ⟨fun x ↦ by cases x; exacts [G.loopless.irrefl _, id]⟩

variable {G r k}

private theorem restrict_connected {s : Set (V ⊕ Fin k)}
    (hs : ((hang G r k).induce s).Connected)
    (hn : (inl ⁻¹' s : Set V).Nonempty)
    (hr : ∀ i : Fin k, inr i ∈ s → inl r ∈ s) :
    (G.induce (inl ⁻¹' s)).Connected := by
  let f : s → (inl ⁻¹' s : Set V) := fun
    | ⟨inl x, hx⟩ => ⟨x, hx⟩
    | ⟨inr i, hi⟩ => ⟨r, hr i hi⟩
  refine (connected_iff _).2 ⟨?_, Set.nonempty_coe_sort.mpr hn⟩
  intro x y
  rw [reachable_iff_reflTransGen]
  have h := (reachable_iff_reflTransGen _ _).mp
    (hs ⟨inl x.val, x.property⟩ ⟨inl y.val, y.property⟩)
  refine Relation.ReflTransGen.lift' f ?_ _ _ h
  rintro ⟨a | i, ha⟩ ⟨b | j, hb⟩ e
  · exact Relation.ReflTransGen.single (show G.Adj a b from e)
  · obtain rfl : a = r := e
    exact Relation.ReflTransGen.refl
  · obtain rfl : b = r := e
    exact Relation.ReflTransGen.refl
  · exact False.elim e

private theorem extend_connected {s : Set (V ⊕ Fin k)}
    (hc : (G.induce (inl ⁻¹' s)).Connected)
    (hr : ∀ i : Fin k, inr i ∈ s → inl r ∈ s) :
    ((hang G r k).induce s).Connected := by
  let f : (G.induce (inl ⁻¹' s)) →g ((hang G r k).induce s) :=
    ⟨fun x ↦ ⟨inl x.val, x.property⟩, fun {_ _} h ↦ h⟩
  obtain ⟨x⟩ := hc.nonempty
  refine (connected_iff_exists_forall_reachable _).2 ⟨f x, ?_⟩
  rintro ⟨y | i, hy⟩
  · exact (hc x ⟨y, hy⟩).map f
  · exact ((hc x ⟨r, hr i hy⟩).map f).trans (Adj.reachable (show r = r from rfl))

private theorem single_leaf {s : Set (V ⊕ Fin k)}
    (hs : ((hang G r k).induce s).Connected)
    (hr : inl r ∉ s) {i : Fin k} (hi : inr i ∈ s) : s = {inr i} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hi, fun y hy ↦ ?_⟩
  by_contra h
  have hne : (⟨inr i, hi⟩ : s) ≠ ⟨y, hy⟩ := fun e ↦ h (congrArg Subtype.val e.symm)
  obtain ⟨⟨z | j, hz⟩, hz'⟩ := (hs _ _).nonempty_neighborSet_left hne
  · exact hr ((show z = r from hz') ▸ hz)
  · exact hz'

private def merge (s : Set V) (t : Set (Fin k)) : Set (V ⊕ Fin k) :=
  {x | Sum.elim (· ∈ s) (· ∈ t) x}

private theorem merge_split (s : Set (V ⊕ Fin k)) :
    merge (inl ⁻¹' s) (inr ⁻¹' s) = s := by
  ext x
  cases x <;> rfl

variable (G r k)

/-- Sets containing the root are free to choose a subset of the new leaves. -/
def throughEquiv : Through (hang G r k) (inl r) ≃ Through G r × Set (Fin k) where
  toFun s :=
    (⟨⟨inl ⁻¹' s.val.val, restrict_connected s.val.property ⟨r, s.property⟩
      (fun _ _ ↦ s.property)⟩, s.property⟩, inr ⁻¹' s.val.val)
  invFun s :=
    ⟨⟨merge s.1.val.val s.2, extend_connected s.1.val.property
      (fun _ _ ↦ s.1.property)⟩, s.1.property⟩
  left_inv _ := Subtype.ext (Subtype.ext (merge_split _))
  right_inv _ := rfl

private def avoidMap : Avoid G r ⊕ Fin k → Avoid (hang G r k) (inl r)
  | inl s => ⟨⟨merge s.val.val ∅, extend_connected s.val.property
      (fun _ hi ↦ False.elim hi)⟩, s.property⟩
  | inr i => ⟨⟨{inr i}, (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨inr i, rfl⟩, fun _ ↦ Reachable.of_subsingleton⟩⟩, by simp⟩

private theorem avoidMap_injective : Function.Injective (avoidMap G r k) := by
  rintro (s | i) (t | j) h <;>
    have e := congrArg (fun u ↦ u.val.val) h
  · exact congrArg inl (Subtype.ext (Subtype.ext (congrArg (inl ⁻¹' ·) e)))
  · exact False.elim (show inr j ∈ (avoidMap G r k (inl s)).val.val from e.symm ▸
      (show inr j ∈ (avoidMap G r k (inr j)).val.val from rfl))
  · exact False.elim (show inr i ∈ (avoidMap G r k (inl t)).val.val from e ▸
      (show inr i ∈ (avoidMap G r k (inr i)).val.val from rfl))
  · exact congrArg inr (inr.inj (Set.singleton_injective e))

private theorem avoidMap_surjective : Function.Surjective (avoidMap G r k) := by
  intro s
  by_cases ht : ∃ i : Fin k, inr i ∈ s.val.val
  · obtain ⟨i, hi⟩ := ht
    exact ⟨inr i, Subtype.ext (Subtype.ext
      (single_leaf s.val.property s.property hi).symm)⟩
  have hn : (inl ⁻¹' s.val.val : Set V).Nonempty := by
    obtain ⟨⟨x | i, hx⟩⟩ := s.val.property.nonempty
    · exact ⟨x, hx⟩
    · exact False.elim (ht ⟨i, hx⟩)
  have he : (∅ : Set (Fin k)) = inr ⁻¹' s.val.val :=
    (Set.not_nonempty_iff_eq_empty.mp ht).symm
  refine ⟨inl ⟨⟨inl ⁻¹' s.val.val, restrict_connected s.val.property hn
    (fun i hi ↦ False.elim (ht ⟨i, hi⟩))⟩, s.property⟩, Subtype.ext (Subtype.ext ?_)⟩
  exact (congrArg (merge (inl ⁻¹' s.val.val)) he).trans (merge_split _)

/-- Sets avoiding the root either stay entirely in the core or are singleton leaves. -/
noncomputable def avoidEquiv : Avoid G r ⊕ Fin k ≃ Avoid (hang G r k) (inl r) :=
  Equiv.ofBijective _ ⟨avoidMap_injective G r k, avoidMap_surjective G r k⟩

variable [Finite V]

theorem count_split : N G = H G r + (Nat.card (Avoid G r) : ℤ) := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (fun s : CSets G ↦ r ∈ s.val))
  rw [Nat.card_sum] at h
  unfold N H
  exact_mod_cast h.symm

omit [Finite V] in
theorem H_hang : H (hang G r k) (inl r) = 2^k * H G r := by
  have ht : Nat.card (Set (Fin k)) = 2^k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]
  unfold H
  rw [Nat.card_congr (throughEquiv G r k), Nat.card_prod, ht, mul_comm]
  simp

/-- Formula (2) of the candidate, with no assumptions on the position of the root. -/
theorem N_hang :
    N (hang G r k) = (N G - H G r) + 2^k * H G r + (k : ℤ) := by
  rw [count_split (hang G r k) (inl r), H_hang,
    ← Nat.card_congr (avoidEquiv G r k), Nat.card_sum, Nat.card_fin, count_split G r]
  push_cast
  ring

@[simp] theorem N_hang_zero : N (hang G r 0) = N G := by
  simp [N_hang]

/-- The comparison with the numerical envelope now uses actual graph counts. -/
theorem compare_hang (d : ℤ) (m l : ℕ) (j x : ℤ) (hd : 25 ≤ d)
    (he : Envelope d m l j x (8 * H G r)) (hc : 8 * N G = core d l j x) :
    8 * N (hang G r (m-l)) ≤ optimum d m ∧
      (8 * N (hang G r (m-l)) = optimum d m ↔ Wins d m l j x (8 * H G r)) := by
  rw [N_hang]
  exact compare_counts d m l j x (N G) (H G r) hd he hc

end Diameter102
