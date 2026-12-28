import Unique
import ModelTransport
import ModelDiam
import Tie

namespace Diameter102.Graph
open SimpleGraph

variable {n d : ℕ}

theorem S_ok (hd : 25 ≤ d) (hn : d+3 ≤ n) : Eligible (S n d) d := by
  obtain ⟨h,g⟩ := S_connected_diam hd hn
  exact ⟨h,model_one hn (by decide) (by omega) (by decide) h,g⟩

theorem T_ok (hd : 25 ≤ d) (hn : d+3 ≤ n) : Eligible (T n d) d := by
  obtain ⟨h,g⟩ := T_connected_diam hd hn
  exact ⟨h,model_one hn (by decide) (by omega) (by decide) h,g⟩

theorem Four_ok (hd : 25 ≤ d) (hn : d+2 ≤ n) : Eligible (Four n d) d := by
  obtain ⟨h,g⟩ := Four_connected_diam hd hn
  exact ⟨h,model_one hn (by decide) (by omega) (by decide) h,g⟩

theorem listed_ok (hd : 25 ≤ d) {G : SimpleGraph (Fin n)} (h : Listed d G) :
    Eligible G d := by
  rcases h with ⟨hn,⟨e⟩⟩|⟨hn,_,⟨e⟩⟩|⟨_,hn,_,⟨e⟩⟩
  · exact (eligible_iso e d).mpr (Four_ok hd (by omega))
  · exact (eligible_iso e d).mpr (S_ok hd hn)
  · exact (eligible_iso e d).mpr (T_ok hd hn)

theorem listed_exists (hn : d+2 ≤ n) : ∃ G : SimpleGraph (Fin n), Listed d G := by
  by_cases h : n = d+2
  · exact ⟨Four n d, Or.inl ⟨h,⟨Iso.refl⟩⟩⟩
  by_cases h' : d % 2 = 0 ∨ d+5 ≤ n
  · exact ⟨S n d, Or.inr (Or.inl ⟨by omega,h',⟨Iso.refl⟩⟩)⟩
  exact ⟨T n d, Or.inr (Or.inr ⟨by omega,by omega,by omega,⟨Iso.refl⟩⟩)⟩
end Diameter102.Graph
