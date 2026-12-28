import EdgeCount
import Attain
namespace Diameter102.Graph
open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {d : ℕ}

/-- A diametral path in the original graph, with no extra chord. -/
structure Spine (G : SimpleGraph V) (d : ℕ) where
  f : Fin (d+1) → V
  inj : Function.Injective f
  step : ∀ i j, i.val + 1 = j.val → G.Adj (f i) (f j)
  far : G.dist (f 0) (f (Fin.last d)) = d
  lower : ∀ i j, j.val ≤ i.val + G.dist (f i) (f j)

theorem spine_exists (h : Eligible G d) : Nonempty (Spine G d) := by
  let : Nonempty V := h.1.nonempty
  obtain ⟨u,v,hv⟩ := G.exists_dist_eq_diam
  obtain ⟨w,hw⟩ := h.1.exists_walk_length_eq_dist u v
  have hw' := hw.trans (hv.trans h.2.2)
  let f := fun i : Fin (d+1) => w.getVert i.val
  refine ⟨⟨f,?_,?_,?_,?_⟩⟩
  · intro i j he
    exact Fin.ext ((w.isPath_of_length_eq_dist hw).getVert_injOn
      (show i.val ≤ w.length by omega) (show j.val ≤ w.length by omega) he)
  · intro i j he
    unfold f
    rw [← he]
    exact w.adj_getVert_succ (by omega)
  · change G.dist (w.getVert 0) (w.getVert d) = d
    rw [w.getVert_zero,show w.getVert d = v by rw [← hw',w.getVert_length]]
    exact hv.trans h.2.2
  · intro i j
    have hi := dist_le (w.take i.val)
    have hj := dist_le (w.drop j.val)
    rw [Walk.take_length, inf_eq_left.mpr (by omega : i.val ≤ w.length)] at hi
    rw [Walk.drop_length] at hj
    have ht := h.1.dist_triangle (u:=u) (v:=f i) (w:=v)
    have hu := h.1.dist_triangle (u:=f i) (v:=f j) (w:=v)
    unfold f at *
    omega

def Spine.flip (P : Spine G d) : Spine G d where
  f i := P.f i.rev
  inj := P.inj.comp Fin.rev_injective
  step := by
    intro i j h
    apply Adj.symm
    apply P.step
    simp only [Fin.val_rev]
    omega
  far := by simpa [dist_comm] using P.far
  lower := by
    intro i j
    have := P.lower j.rev i.rev
    rw [dist_comm]
    simp only [Fin.val_rev] at this
    omega

theorem Spine.chord (P : Spine G d) (i j : Fin (d+1)) (h : G.Adj (P.f i) (P.f j)) :
    i.val+1 = j.val ∨ j.val+1 = i.val := by
  have h1 := P.lower i j
  have h2 := P.lower j i
  rw [dist_eq_one_iff_adj.mpr h] at h1
  rw [dist_eq_one_iff_adj.mpr h.symm] at h2
  have : i ≠ j := fun e => h.ne (congrArg P.f e)
  omega

theorem Spine.reach (P : Spine G d) {x : V} (hx : x ∉ Set.range P.f)
    (u : V) (i j : Fin (d+1)) : (G.deleteEdges {s(u,x)}).Reachable (P.f i) (P.f j) := by
  have H (k : ℕ) (hk : k ≤ d) :
      (G.deleteEdges {s(u,x)}).Reachable (P.f 0) (P.f ⟨k,by omega⟩) := by
    induction k with
    | zero => exact Reachable.refl _
    | succ k ih =>
      refine (ih (by omega)).trans (Adj.reachable ?_)
      rw [deleteEdges_adj]
      refine ⟨P.step _ _ rfl,?_⟩
      intro e
      rcases Sym2.eq_iff.mp (show s(_,_) = s(u,x) from e) with h|h
      · exact hx ⟨_,h.2⟩
      · exact hx ⟨_,h.1⟩
  exact (H i.val (by omega)).symm.trans (H j.val (by omega))
end Diameter102.Graph
