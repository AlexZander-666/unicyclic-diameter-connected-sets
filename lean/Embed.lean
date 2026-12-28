import Ear
namespace Diameter102.Graph
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {d l : ℕ} {P : Spine G d} {a b : Fin (d+1)}

def Detour.label (D : Detour P a b l) (i : Fin (d+l)) :=
  if h : i.val ≤ d then P.f ⟨i.val,by omega⟩ else D.u (i.val-(d+1))

theorem Detour.label_inj (D : Detour P a b l) : Function.Injective D.label := by
  intro i j eq
  unfold Detour.label at eq
  split_ifs at eq
  · exact Fin.ext (congrArg (@Fin.val (d+1)) (P.inj eq))
  · exact (D.off (j.val-(d+1)) (by omega) ⟨_,eq⟩).elim
  · exact (D.off (i.val-(d+1)) (by omega) ⟨_,eq.symm⟩).elim
  · have := D.inj (i.val-(d+1)) (j.val-(d+1)) (by omega) (by omega) eq
    omega

theorem Detour.label_path (D : Detour P a b l) (i : Fin (d+1)) :
    D.label ⟨i.val,by have := D.L; omega⟩ = P.f i := by
  simp only [Detour.label,dif_pos (show i.val ≤ d by omega)]

theorem Detour.label_adj (D : Detour P a b l) (hab : a.val ≤ b.val) {i j : Fin (d+l)}
    (h : (i.val + 1 = j.val ∧ j.val ≤ d) ∨
      (i.val = a.val ∧ j.val = d+1) ∨
      (d < i.val ∧ i.val + 1 = j.val ∧ j.val < d+l) ∨
      (i.val + 1 = d+l ∧ j.val = a.val+(b.val-a.val)) ∨
      (i.val = a.val ∧ d+l ≤ j.val)) : G.Adj (D.label i) (D.label j) := by
  have hl := D.L
  rcases h with h|h|h|h|h
  · unfold Detour.label
    rw [dif_pos (by omega),dif_pos (by omega)]
    exact P.step _ _ h.1
  · have hi : D.label i = P.f a := by
      rw [show i = ⟨a.val,by omega⟩ from Fin.ext h.1]; exact D.label_path a
    rw [hi,Detour.label,dif_neg (by omega),show j.val-(d+1) = 0 by omega]
    exact D.start
  · unfold Detour.label
    rw [dif_neg (by omega),dif_neg (by omega),
      show j.val-(d+1) = i.val-(d+1)+1 by omega]
    exact D.step _ (by omega)
  · have hj : D.label j = P.f b := by
      rw [show j = ⟨b.val,by omega⟩ from Fin.ext (by simp; omega)]; exact D.label_path b
    rw [hj,Detour.label,dif_neg (by omega),show i.val-(d+1) = l-2 by omega]
    exact D.finish
  · omega

def Detour.map (D : Detour P a b l) (hab : a.val ≤ b.val) :
    model (d+l) d a.val (b.val-a.val) l →g G where
  toFun := D.label
  map_rel' := by
    intro i j h
    rcases h.2 with h|h
    · exact D.label_adj hab h
    · exact (D.label_adj hab h).symm

theorem Detour.valid (D : Detour P a b l) (hab : a.val ≤ b.val) :
    2 ≤ l ∧ b.val-a.val ≤ l ∧ 3 ≤ b.val-a.val+l ∧ a.val+(b.val-a.val) ≤ d := by
  have := D.L
  have := D.short
  have := D.girth
  by_cases he : a = b
  · have := D.girth he; omega
  · omega
end Diameter102.Graph
