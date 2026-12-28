import Roots
import TailRoot
namespace Diameter102.Graph
open SimpleGraph Sum Diameter102.Cycle
variable {d n q a : ℕ} {G : SimpleGraph (Fin n)} {r : Fin (d+q)}

theorem tail_loses (hd : 25 ≤ d) (h : MaximalAt d G)
    (hq : q = 2 ∨ q = 3) (ha : a+q ≤ d) (hn : d+q < n)
    (hr : Realized G d a q q r) (hr' : r.val < a) : False := by
  have e := hr.some
  have hg := (eligible_iso e d).mp h.1
  have hp : 0 < r.val := by
    have hc := (connected_hang_iff _ _ _).mp hg.1
    have hb := root_bound_hang _ r (n-(d+q)) hc (by omega) (⟨d,by omega⟩ : Fin (d+q))
    rw [hg.2.2,model_path_dist (by omega) ha (by simp; omega) (le_refl d)] at hb
    simp only at hb
    omega
  have hl : 2 ≤ q := by omega
  have hq' : 3 ≤ q+q := by omega
  let i : Fin a := ⟨a-r.val-1,by omega⟩
  have hi : i.val = a-r.val-1 := rfl
  have he : labelIso ha hl hq' (inl (inr i)) = r := by
    change lab ha hl (inl (inr i)) = r
    apply Fin.ext
    simp only [lab]
    omega
  refine noncontact_loses hd h hq ha hn hr a rfl (Or.inr ⟨↑(a-r.val : ℕ),by omega,by omega,?_⟩)
  have ht := kernel_tail q a (d-(a+q)) (a-r.val) (by omega) (by omega) (by omega)
  rw [show (a:ℤ)+q+↑(d-(a+q)) = d by omega] at ht
  rw [← H_iso (labelIso ha hl hq') (inl (inr i)) |>.trans (congrArg (H _) he)]
  exact ht

theorem positive_listed (hd : 25 ≤ d) (h : MaximalAt d G)
    (hq : q = 2 ∨ q = 3) (ha : a+q ≤ d) (hn : d+q < n)
    (hr : Realized G d a q q r) : Listed d G := by
  have hl : 2 ≤ q := by omega
  have hq' : 3 ≤ q+q := by omega
  by_cases hleft : r.val ≤ a
  · rcases hleft.eq_or_lt with he|ht
    · rw [show r = ⟨a,by omega⟩ from Fin.ext he] at hr
      exact contact_win hd h hq ha hn hr
    · exact (tail_loses hd h hq ha hn hr ht).elim
  by_cases hright : a+q ≤ r.val ∧ r.val ≤ d
  · let f := modelReflectIso ha hl
    have hr2 : Realized G d (d-q-a) q q (f r) :=
      ⟨(hangIsoOfRoot f rfl rfl).comp hr.some⟩
    have hs : (f r).val = d-r.val := by
      simp only [f,modelReflectIso_apply,reflectLabel,if_pos hright.2]
    rcases hright.1.eq_or_lt with he|ht
    · rw [show f r = ⟨d-q-a,by omega⟩ from Fin.ext (by simp only; omega)] at hr2
      exact contact_win hd h hq (by omega) hn hr2
    · exact (tail_loses hd h hq (by omega) hn hr2 (by omega)).elim
  obtain ⟨(u|i)|i,he⟩ := lab_onto ha hl r
  · have e : labelIso ha hl hq' (inl (inl u)) = r := he
    simp only [lab,Fin.ext_iff] at he
    have h0 : u.val ≠ 0 := by split at he <;> omega
    have h1 : u.val ≠ q := by split at he <;> omega
    obtain ⟨z,hz,hzq,heq⟩ := kernel_noncontact q hq u h0 h1 a (d-(a+q))
    rw [show (a:ℤ)+q+↑(d-(a+q)) = d by omega] at heq
    let x := max a (d-(a+q))
    have hc : core d q q a = core d q q x := by
      rcases show (x : ℤ) = a ∨ (x : ℤ) = (d:ℤ)-q-a by unfold x; omega with hx|hx
      · rw [hx]
      · rw [hx]; unfold core; ring
    refine (noncontact_loses hd h hq ha hn hr x hc
      (Or.inl ⟨z,hz,hzq,by unfold x; omega,by unfold x; omega,?_⟩)).elim
    rw [← e, ← H_iso]
    exact heq
  · simp only [lab,Fin.ext_iff] at he
    omega
  · simp only [lab,Fin.ext_iff] at he
    omega

theorem shape_listed (hd : 25 ≤ d) (h : MaximalAt d G) (hs : Shape G d) :
    Listed d G := by
  obtain ⟨l,j,a,r,hl,hn,hj,hg,ha,hr⟩ := hs
  have ht := core_cases hd h hr hl hn hj hg ha
  have : j = l := by omega
  subst j
  rcases hn.eq_or_lt with he|hp
  · exact zero_listed hd h (by omega) ha he.symm hr
  · exact positive_listed hd h (by omega) ha hp hr

theorem full_of_shape (hs : ∀ (d n : ℕ), 25 ≤ d → d+2 ≤ n →
    ∀ G : SimpleGraph (Fin n), MaximalAt d G → Shape G d) : Full :=
  full_of_max fun d n hd hn G h => shape_listed hd h (hs d n hd hn G h)
end Diameter102.Graph
