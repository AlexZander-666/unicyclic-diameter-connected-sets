import Win
import ArcCards
namespace Diameter102.Graph
open SimpleGraph Sum Diameter102.Cycle
variable {d n q a : ℕ} {G : SimpleGraph (Fin n)}

def dropZero {V : Type} (F : SimpleGraph V) (x : V) : hang F x 0 ≃g F where
  toEquiv := Equiv.sumEmpty V (Fin 0)
  map_rel_iff' := by
    rintro (x|i) (y|k)
    · rfl
    · exact Fin.elim0 k
    · exact Fin.elim0 i
    · exact Fin.elim0 i

theorem zero_listed (hd : 25 ≤ d) (h : MaximalAt d G)
    (hq : q = 2 ∨ q = 3) (ha : a+q ≤ d) (hn : n = d+q)
    {r : Fin (d+q)} (hr : Realized G d a q q r) : Listed d G := by
  subst n
  obtain ⟨e⟩ := hr
  rw [Nat.sub_self] at e
  have f := (dropZero _ _).comp e
  rcases hq with rfl|rfl
  · have hm := at_least hd (by omega) h
    rw [count_iso f] at hm
    change optimum _ _ ≤ 8 * N _ at hm
    rw [model_core ha (by decide) (by decide), optimum, show d+2-d = 2 by omega, if_pos rfl] at hm
    have ht := two_no_leaves d 2 a (by omega) (Or.inr rfl)
    have hb := (ht.2.mp (le_antisymm ht.1 hm)).2
    unfold balanced mid at hb
    refine Or.inl ⟨rfl,?_⟩
    rcases hb with hb|hb
    · have f' := (modelReflectIso ha (show 2 ≤ 2 by decide)).comp f
      rw [show d-2-a = (d-1)/2 by omega] at f'
      exact ⟨f'⟩
    · rw [show a = (d-1)/2 by omega] at f; exact ⟨f⟩
  · exact contact_listed hd h ha le_rfl f

theorem contact_win (hd : 25 ≤ d) (h : MaximalAt d G)
    (hq : q = 2 ∨ q = 3) (ha : a+q ≤ d) (hn : d+q < n)
    (hr : Realized G d a q q ⟨a,by omega⟩) : Listed d G := by
  obtain ⟨e⟩ := hr
  have f := (modelHangIso hn.le (by omega) ha).symm.comp e
  rcases hq with rfl|rfl
  · have hm := at_least hd (by omega) h
    rw [count_iso f,model_score hn.le ha (by decide) (by decide),optimum,if_neg (by omega),
      show n-d-2 = n-d-3+1 by omega] at hm
    have hu := h_upper (r:=⟨a,by omega⟩) ha (show 2 ≤ 2 by decide) (by decide)
    rw [model_hub ha (by decide) (by decide)] at hu
    have ht := two_strict d 2 a _ (n-d-3) (by omega) (Or.inr rfl) hu (fun _ => Or.inl rfl)
    exact (ht.not_ge (le_trans (le_max_left _ _) hm)).elim
  · exact contact_listed hd h ha hn.le f

theorem noncontact_loses (hd : 25 ≤ d) (h : MaximalAt d G)
    (hq : q = 2 ∨ q = 3) (ha : a+q ≤ d) (hn : d+q < n)
    {r : Fin (d+q)} (hr : Realized G d a q q r) (x : ℤ)
    (hc : core d q q a = core d q q x)
    (hu : (∃ z : ℤ, 0 < z ∧ z < q ∧ 0 ≤ (d:ℤ)-q-x ∧ (d:ℤ)-q-x ≤ x ∧
      8*H (model (d+q) d a q q) r = arcRoot d q x z) ∨
      (∃ p : ℤ, 1 ≤ p ∧ p < x ∧ 8*H (model (d+q) d a q q) r = tailRoot d q x p)) :
    False := by
  have hm := at_least hd (by omega) h
  rw [realized_score hr ha (by omega) (by omega), hc,optimum,if_neg (by omega)] at hm
  rcases hq with rfl|rfl
  · have hh := h_upper (r:=r) ha (show 2 ≤ 2 by decide) (by decide)
    rw [hc] at hh
    rw [show n-d-2 = n-d-3+1 by omega] at hm
    exact (two_strict d 2 x _ (n-d-3) (by omega) (Or.inr rfl) hh
      (fun _ => Or.inr hu)).not_ge (le_trans (le_max_left _ _) hm)
  · rcases hu with ⟨z,hz,hzq,hR,hL,e⟩|⟨p,hp,hpx,e⟩
    · rw [e] at hm
      exact (off_strict d x z (n-d-3) (by omega) (by omega) hz hzq hR hL).not_ge hm
    · rw [e] at hm
      exact (six_tail_strict d x p (n-d-3) (by omega) hp hpx).not_ge
        (le_trans (le_max_left _ _) hm)
end Diameter102.Graph
