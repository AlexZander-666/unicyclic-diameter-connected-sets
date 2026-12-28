import ConnectedTails
import ModelLeaf

namespace Diameter102.Graph
open SimpleGraph Sum Diameter102.Cycle

variable {d a j l : ℕ}
abbrev Pieces (d a j l : ℕ) := (Fin (j+l) ⊕ Fin a) ⊕ Fin (d-(a+j))

def lab (ha : a+j ≤ d) (hl : 2 ≤ l) : Pieces d a j l → Fin (d+l)
  | inl (inl x) => ⟨if x.val ≤ j then a+x.val else d+(j+l-x.val), by split <;> omega⟩
  | inl (inr y) => ⟨a-1-y.val, by omega⟩
  | inr z => ⟨a+j+1+z.val, by omega⟩

theorem lab_inj (ha : a+j ≤ d) (hl : 2 ≤ l) : Function.Injective (lab ha hl) := by
  rintro ((x|x)|x) ((y|y)|y) eq <;>
    simp only [lab,Fin.ext_iff,inl.injEq,inr.injEq,reduceCtorEq] at * <;>
    (try split_ifs at eq) <;> omega

theorem lab_onto (ha : a+j ≤ d) (hl : 2 ≤ l) : Function.Surjective (lab ha hl) := by
  intro v
  by_cases hv : v.val < a
  · exact ⟨inl (inr ⟨a-1-v.val,by omega⟩),Fin.ext (by simp only [lab]; omega)⟩
  by_cases h : v.val ≤ a+j
  · refine ⟨inl (inl ⟨v.val-a,by omega⟩), Fin.ext ?_⟩
    simp only [lab]
    split <;> omega
  by_cases h' : v.val ≤ d
  · exact ⟨inr ⟨v.val-(a+j+1),by omega⟩, Fin.ext (by simp only [lab]; omega)⟩
  refine ⟨inl (inl ⟨j+l-(v.val-d),by omega⟩), Fin.ext ?_⟩
  simp only [lab]
  split <;> omega

def piecesGraph (d a : ℕ) (b : Fin (j+l)) :=
  addTail (addTail (circle (j+l)) (first b) a) (inl b) (d-(a+j))

noncomputable def labelIso (ha : a+j ≤ d) (hl : 2 ≤ l) (hg : 3 ≤ j+l) :
    piecesGraph (j:=j) (l:=l) d a ⟨j,by omega⟩ ≃g model (d+l) d a j l where
  toEquiv := Equiv.ofBijective (lab ha hl) ⟨lab_inj ha hl,lab_onto ha hl⟩
  map_rel_iff' := by
    intro u v
    change (model (d+l) d a j l).Adj (lab ha hl u) (lab ha hl v) ↔
      (piecesGraph (j:=j) (l:=l) d a ⟨j,by omega⟩).Adj u v
    rcases u with (x|x)|x <;> rcases v with (y|y)|y <;>
      simp only [model, lab, piecesGraph, first, addTail, link, circle, fromRel_adj,
        ne_eq,Fin.ext_iff, inl.injEq, false_and, reduceCtorEq] <;> (try split_ifs) <;> (try omega)
    · have : a - 1 - x.val < a := by omega
      rw [iff_false]; intro h; rcases h.2 with hh|hh <;> omega
    · have : a - 1 - y.val < a := by omega
      rw [iff_false]; intro h; rcases h.2 with hh|hh <;> omega
end Diameter102.Graph
