import Target
import Leaf
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Counting the labelled model via its core and pendant vertices -/

namespace Diameter102.Graph

open SimpleGraph Sum

section
variable {V W : Type*} {G : SimpleGraph V} {F : SimpleGraph W}

/-- Transport a connected induced vertex set by an isomorphism of the ambient graphs. -/
def cSetsIso (e : G ≃g F) : CSets G ≃ CSets F :=
  (Equiv.Set.congr e.toEquiv).subtypeEquiv fun _ ↦
    (e.induce e.injective.bijOn_image).connected_iff

theorem N_iso (e : G ≃g F) : N G = N F :=
  congrArg Int.ofNat (Nat.card_congr (cSetsIso e))

theorem H_iso (e : G ≃g F) (x : V) : H G x = H F (e x) := by
  unfold H
  apply congrArg Int.ofNat
  apply Nat.card_congr
  refine (cSetsIso e).subtypeEquiv fun s ↦ ?_
  change x ∈ s.val ↔ e x ∈ e '' s.val
  exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨_, h, hx⟩ ↦ e.injective hx ▸ h⟩

end

theorem count_iso {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V}
    {F : SimpleGraph W} (e : G ≃g F) : count G = count F :=
  Nat.card_congr (cSetsIso e)

variable {n d a j l : ℕ}

/-- The first d+l labels form the core. Each later label gives one distinct leaf. -/
def modelHangIso (hn : d+l ≤ n) (hl : 2 ≤ l) (ha : a+j ≤ d) :
    model n d a j l ≃g
      hang (model (d+l) d a j l) (⟨a, by omega⟩ : Fin (d+l)) (n-(d+l)) := by
  let e : Fin (d+l) ⊕ Fin (n-(d+l)) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  have el (x : Fin (d+l)) : (e (inl x)).val = x.val := rfl
  have er (i : Fin (n-(d+l))) : (e (inr i)).val = d+l+i.val := rfl
  refine RelIso.symm { toEquiv := e, map_rel_iff' := ?_ }
  rintro (x | i) (y | k)
  · simp only [model, fromRel_adj, ne_eq, Fin.ext_iff, el, hang]
  · simp only [model, fromRel_adj, ne_eq, Fin.ext_iff, el, er, hang]
    omega
  · simp only [model, fromRel_adj, ne_eq, Fin.ext_iff, el, er, hang]
    omega
  · simp only [model, fromRel_adj, ne_eq, Fin.ext_iff, er, hang, iff_false]
    omega

/-- All connected induced vertex sets in the model, including singleton leaves. -/
theorem N_model (hn : d+l ≤ n) (hl : 2 ≤ l) (ha : a+j ≤ d) :
    let C := model (d+l) d a j l
    let r : Fin (d+l) := ⟨a, by omega⟩
    N (model n d a j l) = (N C - H C r) + 2^(n-(d+l)) * H C r + (↑(n-(d+l)) : ℤ) := by
  exact (N_iso (modelHangIso hn hl ha)).trans (N_hang _ _ _)

/-- The core's numbering, in particular the hub's label, is unchanged. -/
theorem modelHangIso_symm_inl (hn : d+l ≤ n) (hl : 2 ≤ l) (ha : a+j ≤ d)
    (v : Fin (d+l)) :
    (modelHangIso hn hl ha).symm (inl v) = (⟨v.val, by omega⟩ : Fin n) := rfl

theorem H_model (hn : d+l ≤ n) (hl : 2 ≤ l) (ha : a+j ≤ d) :
    H (model n d a j l) ⟨a, by omega⟩ =
      2^(n-(d+l)) * H (model (d+l) d a j l) ⟨a, by omega⟩ := by
  exact (H_iso (modelHangIso hn hl ha).symm
    (inl (⟨a, by omega⟩ : Fin (d+l)))).symm.trans (H_hang _ _ _)

/-- The integer score of the labelled model uses eight times the actual core counts. -/
theorem count_model_scaled (hn : d+l ≤ n) (hl : 2 ≤ l) (ha : a+j ≤ d) :
    let C := model (d+l) d a j l
    let r : Fin (d+l) := ⟨a, by omega⟩
    8 * (count (model n d a j l) : ℤ) = value (8*N C) (8*H C r) (n-d-l) := by
  change 8 * N (model n d a j l) = _
  rw [N_model hn hl ha, leaf_scale, Nat.sub_sub]

/-- Once the core identity and the envelope are known, the comparison and the equality
test apply to the original finite graph. -/
theorem compare_model (hn : d+l ≤ n) (hl : 2 ≤ l) (ha : a+j ≤ d) (hd : 25 ≤ d)
    (he : Envelope d (n-d) l j a (8*H (model (d+l) d a j l) ⟨a, by omega⟩))
    (hc : 8*N (model (d+l) d a j l) = core d l j a) :
    8 * (count (model n d a j l) : ℤ) ≤ optimum d (n-d) ∧
      (8 * (count (model n d a j l) : ℤ) = optimum d (n-d) ↔
        Wins d (n-d) l j a (8*H (model (d+l) d a j l) ⟨a, by omega⟩)) := by
  rw [count_model_scaled hn hl ha, hc]
  exact classify _ _ _ _ _ _ (by omega) he

end Diameter102.Graph
