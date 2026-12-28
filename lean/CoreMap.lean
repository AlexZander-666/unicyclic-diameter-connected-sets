import Label
import GraphCards
import Eligible

namespace Diameter102.Graph
open SimpleGraph Sum Diameter102.Cycle
variable {d a j l n : ℕ}

theorem H_conn {V : Type} (G : SimpleGraph V) (r : V) :
    H G r = ({s ∈ connSets G | r ∈ s}.ncard : ℤ) := by
  rw [← Nat.card_coe_set_eq]
  unfold H
  congr 1
  exact Nat.card_congr
    { toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem model_core (ha : a+j ≤ d) (hl : 2 ≤ l) (hg : 3 ≤ j+l) :
    8 * N (model (d+l) d a j l) = core d l j a := by
  rw [← N_iso (labelIso ha hl hg)]
  have h := kernel_count j l a (d-(a+j)) (by omega)
  rw [show (a : ℤ) + j + ↑(d-(a+j)) = d by omega] at h
  exact h

theorem model_hub (ha : a+j ≤ d) (hl : 2 ≤ l) (hg : 3 ≤ j+l) :
    8 * H (model (d+l) d a j l) ⟨a,by omega⟩ = hub d l j a := by
  let b : Fin (j+l) := ⟨j,by omega⟩
  let u : Pieces d a j l := inl (inl (first b))
  have he : labelIso ha hl hg u = ⟨a,by omega⟩ := by
    change lab ha hl u = _
    simp [lab,u,first]
  rw [← he, ← H_iso, H_conn]
  have h := kernel_hub b a (d-(a+j))
  have hb : b.val = j := rfl
  rw [show (a : ℤ) + b.val + ↑(d-(a+j)) = d by omega,
    show ((j+l:ℕ) : ℤ) - b.val = l by omega,hb] at h
  exact h

theorem model_score (hn : d+l ≤ n) (ha : a+j ≤ d) (hl : 2 ≤ l) (hg : 3 ≤ j+l) :
    8 * (count (model n d a j l) : ℤ) =
      value (core d l j a) (hub d l j a) (n-d-l) := by
  rw [count_model_scaled hn hl ha, model_core ha hl hg, model_hub ha hl hg]
end Diameter102.Graph
