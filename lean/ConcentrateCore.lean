import Concentration
import Reflection
import Win

/-! # Concentration outside a retained induced diametral core -/

namespace Diameter102.Graph
open SimpleGraph Sum

variable {n d a j l : ℕ} {M : SimpleGraph (Fin n)} {V : Type}

/-- A graph with pendant complement is a leaf extension of the induced graph.
The identification is the original inclusion on both sets of vertices. -/
noncomputable def inducedLeavesIso {G : SimpleGraph V} {s : Set V}
    {r : (sᶜ : Set V) → s} (hr : ∀ i z, G.Adj i.val z ↔ z = (r i).val) :
    attachLeaves (G.induce s) r ≃g G := by
  classical
  refine { toEquiv := Equiv.Set.sumCompl s, map_rel_iff' := ?_ }
  rintro (x|i) (y|t)
  · exact Iff.rfl
  · change G.Adj x.val t.val ↔ x = r t
    rw [adj_comm, hr, Subtype.ext_iff]
  · change G.Adj i.val y.val ↔ y = r i
    rw [hr, Subtype.ext_iff]
  · change G.Adj i.val t.val ↔ False
    rw [hr, iff_false]
    exact fun he ↦ t.property (he.symm ▸ (r i).property)

/-- A maximizing graph has a unique common attachment point if the complement is
nonempty. With empty complement any original vertex serves as the attachment point. -/
theorem MaximalAt.concentrate_induce (hm : MaximalAt d M) (hd : 2 ≤ d)
    {s : Set (Fin n)} (u v : s) (hp : M.dist u.val v.val = d)
    (hleaf : ∀ i ∉ s, ∃ x ∈ s, ∀ z, M.Adj i z ↔ z = x) :
    ∃ x : s, (∀ i ∉ s, ∀ z, M.Adj i z ↔ z = x.val) ∧
      Nonempty (M ≃g hang (M.induce s) x (n - Nat.card s)) := by
  have hex (i : (sᶜ : Set (Fin n))) : ∃ x : s, ∀ z, M.Adj i.val z ↔ z = x.val := by
    obtain ⟨x, hx, he⟩ := hleaf i.val i.property
    exact ⟨⟨x, hx⟩, he⟩
  choose r hr using hex
  let e := inducedLeavesIso hr
  have hdist := dist_transport e (e.connected_iff.mpr hm.1.1) (inl u) (inl v)
  obtain ⟨x, hx, he⟩ := hm.concentrate_pair hd e.symm u v (hdist.symm.trans hp)
  refine ⟨x, fun i hi z ↦ ?_, he⟩
  exact (hr ⟨i, hi⟩ z).trans (by rw [hx])

/-- If the retained core is a labelled model, this gives the precise vertex count
and the single-root representation used in the score comparison. -/
theorem MaximalAt.concentrate_model (hm : MaximalAt d M) (hd : 2 ≤ d)
    {s : Set (Fin n)} (u v : s) (hp : M.dist u.val v.val = d)
    (hleaf : ∀ i ∉ s, ∃ x ∈ s, ∀ z, M.Adj i z ↔ z = x)
    (e : M.induce s ≃g model (d+l) d a j l) :
    d+l ≤ n ∧ ∃ x, Nonempty (M ≃g hang (model (d+l) d a j l) x (n-(d+l))) := by
  obtain ⟨x, _, ⟨f⟩⟩ := hm.concentrate_induce hd u v hp hleaf
  have hc := Nat.card_eq_of_equiv_fin e.toEquiv
  have hn := Nat.card_eq_of_equiv_fin f.symm.toEquiv
  rw [Nat.card_sum, Nat.card_fin] at hn
  exact ⟨by omega, e x, ⟨(hangIsoOfRoot e rfl (by omega)).comp f⟩⟩

/-- In a connected graph a leaf outside a nonempty core must point into the core
if every vertex off the core is a leaf. -/
theorem leaves_point_into {G : SimpleGraph V} (hc : G.Connected)
    {s : Set V} (u : s) (h : ∀ w ∉ s, (G.neighborSet w).Subsingleton) :
    ∀ i ∉ s, ∃ x ∈ s, ∀ z, G.Adj i z ↔ z = x := by
  intro i hi
  have hne : i ≠ u.val := fun e ↦ hi (e.symm ▸ u.property)
  obtain ⟨p, hp⟩ := hc.exists_isPath i u.val
  obtain ⟨x, hx, q, rfl⟩ := p.exists_eq_cons_of_ne hne
  refine ⟨x, ?_, fun z ↦ ⟨fun hz ↦ h i hi hz hx, fun he ↦ he.symm ▸ hx⟩⟩
  by_contra hn
  have hxu : x ≠ u.val := fun e ↦ hn (e.symm ▸ u.property)
  exact hp.not_mem_support_of_subsingleton_neighborSet hx.ne.symm hxu (h x hn) (by simp)

theorem MaximalAt.shape_of_induce (hm : MaximalAt d M) (hd : 2 ≤ d)
    {s : Set (Fin n)} (u v : s) (hp : M.dist u.val v.val = d)
    (hleaf : ∀ i ∉ s, (M.neighborSet i).Subsingleton)
    (e : M.induce s ≃g model (d+l) d a j l)
    (hl : 2 ≤ l) (hj : j ≤ l) (hg : 3 ≤ j+l) (ha : a+j ≤ d) : Shape M d := by
  obtain ⟨hn, x, he⟩ := hm.concentrate_model hd u v hp
    (leaves_point_into hm.1.1 u hleaf) e
  exact ⟨l,j,a,x,hl,hn,hj,hg,ha,he⟩

end Diameter102.Graph
