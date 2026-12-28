import Attain
import Reflection
import HangLegal

namespace Diameter102.Graph
open SimpleGraph Sum
variable {d n l a j : ℕ} {G : SimpleGraph (Fin n)}

def Realized (G : SimpleGraph (Fin n)) (d a j l : ℕ) (r : Fin (d+l)) :=
  Nonempty (G ≃g hang (model (d+l) d a j l) r (n-(d+l)))

def Shape (G : SimpleGraph (Fin n)) (d : ℕ) :=
  ∃ (l j a : ℕ) (r : Fin (d+l)), 2 ≤ l ∧ d+l ≤ n ∧ j ≤ l ∧ 3 ≤ j+l ∧
    a+j ≤ d ∧ Realized G d a j l r

theorem at_least (hd : 25 ≤ d) (hn : d+2 ≤ n) (h : MaximalAt d G) :
    optimum d (n-d) ≤ 8 * (count G : ℤ) := by
  obtain ⟨F,hF,hc⟩ := graph_attained hd hn
  have := h.2 F hF
  omega

theorem realized_score {r : Fin (d+l)} (h : Realized G d a j l r)
    (ha : a+j ≤ d) (hl : 2 ≤ l) (hg : 3 ≤ j+l) :
    8 * (count G : ℤ) = value (core d l j a) (8*H (model (d+l) d a j l) r) (n-d-l) := by
  obtain ⟨e⟩ := h
  rw [count_iso e]
  change 8 * N _ = _
  rw [N_hang,leaf_scale,model_core ha hl hg,Nat.sub_sub]

theorem h_upper {r : Fin (d+l)} (ha : a+j ≤ d) (hl : 2 ≤ l) (hg : 3 ≤ j+l) :
    8*H (model (d+l) d a j l) r ≤ core d l j a := by
  rw [← model_core ha hl hg, count_split _ r]
  have : 0 ≤ (Nat.card (Avoid (model (d+l) d a j l) r) : ℤ) := by positivity
  omega

theorem core_cases (hd : 25 ≤ d) (h : MaximalAt d G)
    {r : Fin (d+l)} (hr : Realized G d a j l r) (hl : 2 ≤ l)
    (hn : d+l ≤ n) (hj : j ≤ l) (hg : 3 ≤ j+l) (ha : a+j ≤ d) :
    (l = 2 ∧ j = 2) ∨ (l = 3 ∧ j = 3) := by
  by_contra hn'
  have hm := at_least hd (by omega) h
  rw [realized_score hr ha hl hg] at hm
  have he : Envelope d (n-d) l j a (8*H (model (d+l) d a j l) r) := by
    refine ⟨hl,by omega,by omega,by omega,by omega,by omega,by omega,?_,
      h_upper ha hl hg,?_,?_⟩
    · unfold H
      positivity
    · intro h1 h2
      exact (hn' (Or.inl ⟨h1,by omega⟩)).elim
    · intro h1 h2
      exact (hn' (Or.inr ⟨h1,by omega⟩)).elim
  have hc := classify _ _ _ _ _ _ (by omega) he
  have hw := hc.2.mp (le_antisymm hc.1 hm)
  unfold Wins at hw
  omega

theorem contact_listed (hd : 25 ≤ d) (h : MaximalAt d G)
    (ha : a+3 ≤ d) (hn : d+3 ≤ n) (e : G ≃g model n d a 3 3) : Listed d G := by
  have hm := at_least hd (by omega) h
  rw [count_iso e,model_score hn ha (by decide) (by decide),optimum,if_neg (by omega)] at hm
  have hh := contact_class d a (n-d-3)
  have hw := hh.2.mp (le_antisymm hh.1 hm)
  unfold Selected mid at hw
  rcases hw with ⟨h1,h2⟩|⟨h1,h2⟩
  · have : a = (d-1)/2 := by omega
    subst a
    exact Or.inr (Or.inl ⟨hn,by omega,⟨e⟩⟩)
  · have : a = (d-3)/2 := by omega
    subst a
    by_cases ho : d % 2 = 1
    · exact Or.inr (Or.inr ⟨ho,hn,by omega,⟨e⟩⟩)
    have e' : n = d+3 := by omega
    subst n
    have f := (modelReflectIso ha (show 2 ≤ 3 by decide)).comp e
    rw [show d - 3 - (d-3)/2 = (d-1)/2 by omega] at f
    exact Or.inr (Or.inl ⟨hn,by omega,⟨f⟩⟩)
end Diameter102.Graph
