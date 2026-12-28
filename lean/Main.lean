import Embed
import Shape
import BridgeSplit
import ImageCore
import ConcentrateCore
import PullLegal

namespace Diameter102.Graph
open SimpleGraph Sum

variable {d n : ℕ} {G : SimpleGraph (Fin n)}

theorem maximal_no_branch (hd : 0 < d) (hm : MaximalAt d G) : NoBranch G d := by
  intro p x u v _ hb hp hu hv
  by_contra hs
  let U : bridgeSide G p x := ⟨u,hu⟩
  let V : bridgeSide G p x := ⟨v,hv⟩
  let e := bridgeSplitIso hm.1.1 hb
  have hel := (eligible_iso e d).mpr hm.1
  have he : (Pull.original (G.induce (bridgeSide G p x)) (G.induce (bridgeSide G p x)ᶜ)
      ⟨p,bridgeSide_self⟩ ⟨x,bridgeSide_other hb⟩).dist (inl U) (inl V) = d :=
    (dist_transport e hel.1 _ _).symm.trans hp
  let : Nontrivial ((bridgeSide G p x)ᶜ : Set (Fin n)) :=
    bridgeSide_compl_nontrivial hm.1.1 hb hs
  obtain ⟨hE,hgain⟩ := Pull.pull_improves _ _ _ _ hd hel U V he
  rw [count_iso e] at hgain
  exact hgain.not_ge (hm.compare (Nat.card_eq_of_equiv_fin e.toEquiv) hE)

theorem bare_connected {a j l : ℕ} (hl : 2 ≤ l) (ha : a+j ≤ d) :
    (model (d+l) d a j l).Connected := by
  let F := model (d+l) d a j l
  let z : Fin (d+l) := ⟨0,by omega⟩
  have hz : z.val = 0 := rfl
  have H (i : ℕ) (hi : i < d+l) : F.Reachable z ⟨i,hi⟩ := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases he : i = 0
      · subst i; exact Reachable.rfl
      by_cases h1 : i = d+1
      · refine (ih a (by omega) (by omega)).trans (Adj.reachable ?_)
        exact ⟨by simp; omega,Or.inl (Or.inr (Or.inl ⟨rfl,h1⟩))⟩
      refine (ih (i-1) (by omega) (by omega)).trans (Adj.reachable ?_)
      refine ⟨by simp; omega, Or.inl ?_⟩
      by_cases h2 : i ≤ d
      · exact Or.inl ⟨by simp; omega,h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by simp; omega,by simp; omega,hi⟩))
  rw [connected_iff]
  exact ⟨fun i k => (H i.val i.isLt).symm.trans (H k.val k.isLt),⟨z⟩⟩

theorem maximal_shape (hd : 25 ≤ d) (hm : MaximalAt d G) : Shape G d := by
  have hb := maximal_no_branch (by omega) hm
  obtain ⟨P,a,b,l,hab,⟨D⟩⟩ := detour_exists hm.1 hb
  obtain ⟨hl,hj,hg,ha⟩ := D.valid hab
  let f := D.map hab
  have hf : Function.Injective f := D.label_inj
  have hc := bare_connected hl ha
  have hK := model_one le_rfl hl ha hg hc
  have H (i : Fin (d+1)) : P.f i ∈ Set.range f :=
    ⟨⟨i.val,by omega⟩,D.label_path i⟩
  have hout := imageCore_leaves hm.1.1 hm.1.2.1 hc hK f hf hb (H 0) (H (Fin.last d)) P.far
  exact hm.shape_of_induce (by omega) ⟨_,H 0⟩ ⟨_,H (Fin.last d)⟩ P.far hout
    (imageCoreIso hm.1.2.1 hc hK f hf) hl hj hg ha

/-- All finite labelled unicyclic graphs of order n and diameter d in the stated range. -/
theorem main : Full := full_of_shape fun _ _ hd _ _ hm => maximal_shape hd hm
#print axioms main
end Diameter102.Graph
