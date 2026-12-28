import Attain
import HangLegal
import ModelTransport

/-! # Concentration of the extra leaves of a maximal graph -/

namespace Diameter102.Graph
open SimpleGraph Sum

variable {n d a b : ℕ} {M : SimpleGraph (Fin n)} {V L : Type} {G : SimpleGraph V}

/-- A competitor may have any finite vertex type of the required cardinality. -/
theorem MaximalAt.compare [Finite V] (hm : MaximalAt d M) (hc : Nat.card V = n)
    (hg : Eligible G d) : count G ≤ count M := by
  let e := Iso.map (Finite.equivFinOfCardEq hc) G
  rw [count_iso e]
  exact hm.2 _ ((eligible_iso e d).mp hg)

section Split
variable [Finite V] {x y : V}

private theorem no_improvement (hm : MaximalAt d M)
    (e : M ≃g hang (hang G x a) (inl y) b) (z : V)
    (hz : Eligible (hang G z (a+b)) d)
    (h : count (hang (hang G x a) (inl y) b) < count (hang G z (a+b))) : False := by
  have hc := Nat.card_eq_of_equiv_fin e.symm.toEquiv
  rw [consolidate_order] at hc
  rw [← count_iso e] at h
  exact h.not_ge (hm.compare hc hz)

/-- Consolidation contradicts maximality if the two groups have different roots
and the core still has diameter at least d. -/
theorem MaximalAt.same_root (hm : MaximalAt d M) (hd : 2 ≤ d)
    (e : M ≃g hang (hang G x a) (inl y) b) (ha : 0 < a) (hb : 0 < b)
    (hD : d ≤ G.diam) : x = y := by
  by_contra hne
  obtain ⟨z, _, hz, h⟩ := move_eligible G x y a b hd ha hb hne ((eligible_iso e d).mp hm.1) hD
  exact no_improvement hm e z hz h

/-- The same conclusion, using a retained diametral pair in the expanded graph. -/
theorem MaximalAt.same_root_pair (hm : MaximalAt d M) (hd : 2 ≤ d)
    (e : M ≃g hang (hang G x a) (inl y) b) (ha : 0 < a) (hb : 0 < b)
    (u v : V) (hp : (hang (hang G x a) (inl y) b).dist (inl (inl u)) (inl (inl v)) = d) :
    x = y := by
  by_contra hne
  obtain ⟨z, _, hz, h⟩ := move_eligible_pair G x y a b hd ha hb hne
    ((eligible_iso e d).mp hm.1) u v hp
  exact no_improvement hm e z hz h

end Split

/-- Each extra leaf i is joined to exactly the original vertex r i. -/
def attachLeaves (G : SimpleGraph V) (r : L → V) : SimpleGraph (V ⊕ L) where
  Adj
    | inl x, inl y => G.Adj x y
    | inl x, inr i => x = r i
    | inr i, inl y => y = r i
    | inr _, inr _ => False
  symm := ⟨fun {x y} ↦ by cases x <;> cases y; exacts [Adj.symm, id, id, id]⟩
  loopless := ⟨fun x ↦ by cases x; exacts [G.loopless.irrefl _, id]⟩

private abbrev Others (i j : L) := {t : L // t ≠ i ∧ t ≠ j}

private def pack (i j : L) : ((V ⊕ Others i j) ⊕ Fin 1) ⊕ Fin 1 → V ⊕ L
  | inl (inl (inl x)) => inl x
  | inl (inl (inr t)) => inr t.val
  | inl (inr _) => inr i
  | inr _ => inr j

private theorem pack_bijective {i j : L} (h : i ≠ j) :
    Function.Bijective (pack (V := V) i j) := by
  constructor
  · rintro (((x|x)|x)|x) (((y|y)|y)|y) he <;>
      simp only [pack, inl.injEq, inr.injEq, reduceCtorEq, Subtype.val_inj] at he ⊢
    all_goals first
      | exact he
      | exact False.elim he
      | exact Subsingleton.elim _ _
      | exact x.property.1 he
      | exact x.property.2 he
      | exact y.property.1 he.symm
      | exact y.property.2 he.symm
      | exact h he
      | exact h he.symm
  · rintro (x | t)
    · exact ⟨inl (inl (inl x)), rfl⟩
    by_cases hi : t = i
    · exact ⟨inl (inr 0), congrArg inr hi.symm⟩
    by_cases hj : t = j
    · exact ⟨inr 0, congrArg inr hj.symm⟩
    exact ⟨inl (inl (inr ⟨t, hi, hj⟩)), rfl⟩

private noncomputable def splitTwo (G : SimpleGraph V) (r : L → V)
    {i j : L} (h : i ≠ j) :
    hang (hang (attachLeaves G (fun t : Others i j ↦ r t.val))
      (inl (r i)) 1) (inl (inl (r j))) 1 ≃g attachLeaves G r where
  toEquiv := Equiv.ofBijective _ (pack_bijective h)
  map_rel_iff' := by
    rintro (((x|x)|x)|x) (((y|y)|y)|y) <;>
      simp [Equiv.ofBijective_apply, pack, attachLeaves, hang]

/-- Relabelling a connected graph preserves distances of specified vertices. -/
theorem dist_transport {W : Type} {F : SimpleGraph W}
    (e : G ≃g F) (hc : G.Connected) (x y : V) : F.dist (e x) (e y) = G.dist x y := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
    have h := dist_le (p.map e.toHom)
    rwa [Walk.length_map, hp] at h
  · obtain ⟨p, hp⟩ := (e.connected_iff.mp hc).exists_walk_length_eq_dist (e x) (e y)
    have h := dist_le (p.map e.symm.toHom)
    rw [Walk.length_map, hp] at h
    change G.dist (e.symm (e x)) (e.symm (e y)) ≤ _ at h
    simpa using h

section Arbitrary
variable [Finite V] [Finite L] {r : L → V}

/-- Remove just i and j, treating all other leaves as part of the base graph.
The given old pair still realizes d, so the selected leaves must share their root. -/
theorem MaximalAt.leaves_constant_pair (hm : MaximalAt d M) (hd : 2 ≤ d)
    (e : M ≃g attachLeaves G r) (u v : V)
    (hp : (attachLeaves G r).dist (inl u) (inl v) = d) (i j : L) : r i = r j := by
  by_cases h : i = j
  · exact congrArg r h
  let f := splitTwo G r h
  have hc := f.connected_iff.mpr (e.connected_iff.mp hm.1.1)
  have hdist := dist_transport f hc (inl (inl (inl u))) (inl (inl (inl v)))
  have hroots := hm.same_root_pair hd (f.symm.comp e) (by decide) (by decide)
    (inl u) (inl v) (hdist.symm.trans hp)
  exact inl.inj hroots

end Arbitrary

private theorem collapse_walk {r : L → V} {x y : V ⊕ L}
    (p : (attachLeaves G r).Walk x y) :
    G.dist (Sum.elim id r x) (Sum.elim id r y) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x z y e p ih =>
    have h : G.Adj (Sum.elim id r x) (Sum.elim id r z) ∨ Sum.elim id r x = Sum.elim id r z := by
      cases x <;> cases z
      · exact .inl e
      · exact .inr e
      · exact .inr (Eq.symm e)
      · exact False.elim e
    rw [Walk.length_cons]
    rcases h with h|h
    · have ht := h.reachable.dist_triangle_left (Sum.elim id r y)
      rw [dist_eq_one_iff_adj.mpr h] at ht
      omega
    · rw [h]
      omega

/-- Extra leaves do not supply shortcuts between original vertices. -/
theorem dist_le_attachLeaves {r : L → V} (hc : (attachLeaves G r).Connected) (u v : V) :
    G.dist u v ≤ (attachLeaves G r).dist (inl u) (inl v) := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist (inl u) (inl v)
  rw [← hp]
  exact collapse_walk p

section Arbitrary
variable [Finite V] [Finite L] {r : L → V}

/-- If the old core has diameter at least d, then a maximizing attachment map is constant. -/
theorem MaximalAt.leaves_constant (hm : MaximalAt d M) (hd : 2 ≤ d)
    (e : M ≃g attachLeaves G r) (hD : d ≤ G.diam) (i j : L) : r i = r j := by
  have hg := (eligible_iso e d).mp hm.1
  let : Nonempty V := ⟨r i⟩
  let : Nonempty (V ⊕ L) := ⟨inl (r i)⟩
  obtain ⟨u, v, h⟩ := G.exists_dist_eq_diam
  refine hm.leaves_constant_pair hd e u v (le_antisymm ?_ ?_) i j
  · exact (dist_le_diam (connected_iff_ediam_ne_top.mp hg.1)).trans_eq hg.2.2
  · exact (hD.trans h.ge).trans (dist_le_attachLeaves hg.1 u v)

end Arbitrary

/-- Reindex a constant fibre of pendant vertices by any finite type of the same size. -/
noncomputable def attachLeavesHangIso [Finite L] {r : L → V} (G : SimpleGraph V) (x : V)
    (hr : ∀ i, r i = x) {k : ℕ} (hk : Nat.card L = k) :
    attachLeaves G r ≃g hang G x k where
  toEquiv := Equiv.sumCongr (Equiv.refl V) (Finite.equivFinOfCardEq hk)
  map_rel_iff' := by
    rintro (u|i) (v|j)
    · exact Iff.rfl
    · change u = x ↔ u = r j
      rw [hr]
    · change v = x ↔ v = r i
      rw [hr]
    · exact Iff.rfl

/-- Includes the empty fibre. The retained vertex u supplies a root in that case. -/
theorem MaximalAt.concentrate_pair [Finite V] [Finite L] {r : L → V}
    (hm : MaximalAt d M) (hd : 2 ≤ d) (e : M ≃g attachLeaves G r)
    (u v : V) (hp : (attachLeaves G r).dist (inl u) (inl v) = d) :
    ∃ x : V, (∀ i, r i = x) ∧ Nonempty (M ≃g hang G x (n - Nat.card V)) := by
  obtain ⟨x, hx⟩ : ∃ x, ∀ i, r i = x := by
    rcases isEmpty_or_nonempty L with h|h
    · exact ⟨u, isEmptyElim⟩
    · obtain ⟨j⟩ := h
      exact ⟨r j, fun i ↦ hm.leaves_constant_pair hd e u v hp i j⟩
  have hc := Nat.card_eq_of_equiv_fin e.symm.toEquiv
  rw [Nat.card_sum] at hc
  exact ⟨x, hx, ⟨(attachLeavesHangIso G x hx (by omega)).comp e⟩⟩

end Diameter102.Graph
