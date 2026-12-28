import CoreMap
namespace Diameter102.Graph
open SimpleGraph
variable {n d : ℕ}

theorem listed_score (hd : 25 ≤ d) {G : SimpleGraph (Fin n)} (h : Listed d G) :
    8 * (count G : ℤ) = optimum d (n-d) := by
  have hm : (((d-1)/2 : ℕ) : ℤ) = mid d := by unfold mid; omega
  have ht : (((d-3)/2 : ℕ) : ℤ) = mid d - 1 := by unfold mid; omega
  rcases h with ⟨hn,⟨e⟩⟩|⟨hn,h,⟨e⟩⟩|⟨ho,hn,h,⟨e⟩⟩
  · rw [count_iso e,Four,model_score (by omega) (by omega) (by decide) (by decide),
      show n-d = 2 by omega,hm]
    simpa [value,optimum] using
      ((two_no_leaves d 2 (mid d) (by omega) (Or.inr rfl)).2.mpr ⟨rfl,Or.inr rfl⟩)
  · rw [count_iso e,S,model_score hn (by omega) (by decide) (by decide),
      hm, optimum, if_neg (by omega)]
    apply (switch d (n-d-3)).1.mpr
    unfold mid
    omega
  · rw [count_iso e,T,model_score hn (by omega) (by decide) (by decide),
      ht, optimum, if_neg (by omega)]
    apply (switch d (n-d-3)).2.mpr
    unfold mid
    omega

theorem graph_attained (hd : 25 ≤ d) (hn : d+2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), Eligible G d ∧ 8 * (count G : ℤ) = optimum d (n-d) := by
  obtain ⟨G,h⟩ := listed_exists hn
  exact ⟨G,listed_ok hd h,listed_score hd h⟩

def MaximalAt (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :=
  Eligible G d ∧ ∀ F : SimpleGraph (Fin n), Eligible F d → count F ≤ count G

theorem maximize (hd : 25 ≤ d) (hn : d+2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), MaximalAt d G := by
  classical
  obtain ⟨G,hG,_⟩ := graph_attained hd hn
  let A := {F : SimpleGraph (Fin n) | Eligible F d}
  obtain ⟨F,hF,h⟩ := (Set.toFinite A).exists_maximalFor count A (show A.Nonempty from ⟨G,hG⟩)
  exact ⟨F,hF,fun H hH => le_of_not_gt (fun h' => h'.not_ge (h hH h'.le))⟩

theorem full_of_max (h : ∀ (d n : ℕ), 25 ≤ d → d+2 ≤ n →
    ∀ G : SimpleGraph (Fin n), MaximalAt d G → Listed d G) : Full := by
  intro d n hd hn
  obtain ⟨F,hF⟩ := maximize hd hn
  have hf := listed_score hd (h d n hd hn F hF)
  refine ⟨graph_attained hd hn,?_,fun ho he => tie_distinct hd he ho⟩
  intro G
  refine ⟨fun hg => ?_,?_,fun hg => ⟨listed_ok hd hg,listed_score hd hg⟩⟩
  · have := hF.2 G hg
    omega
  · rintro ⟨hg,he⟩
    refine h d n hd hn G ⟨hg,fun H hH => ?_⟩
    have := hF.2 H hH
    omega
end Diameter102.Graph
