import SixCycle

/-! # The complete integer comparison after the combinatorial reduction

m = n-d, l is the length of the extra arc, j the length of the original arc,
x the oriented first tail length and H eight times the count through a root.
At zero leaves H can be any dummy count between zero and the total.
Only necessary root constraints are used, so this is a relaxation of the
graph parameter space. Attainment is proved within this space as well.
-/

namespace Diameter102

/-- The numerical envelope. All root positions are retained in equal short arcs.
For a zero-leaf core no root condition is imposed. -/
structure Envelope (d : ℤ) (m l : ℕ) (j x H : ℤ) : Prop where
  minLength : 2 ≤ l
  enough : l ≤ m
  arcNonneg : 0 ≤ j
  arcShort : j ≤ (l:ℤ)
  cycle : 3 ≤ j + (l:ℤ)
  left : 0 ≤ x
  right : x ≤ d-j
  rootNonneg : 0 ≤ H
  inclusion : H ≤ core d (l:ℤ) j x
  four : l = 2 → j = 2 → 2 < m → RootAt d 2 x H
  six : l = 3 → j = 3 → 3 < m → RootAt d 3 x H

def optimum (d : ℤ) (m : ℕ) :=
  if m = 2 then core d 2 2 (balanced d) else best d (m-3)

def Wins (d : ℤ) (m l : ℕ) (j x H : ℤ) : Prop :=
  (m = 2 ∧ l = 2 ∧ j = 2 ∧ (x = balanced d ∨ x = mid d)) ∨
  (3 ≤ m ∧ l = 3 ∧ j = 3 ∧ Selected d (m-3) x ∧ (m = 3 ∨ H = hub d 3 3 x))

/-- Global bound and both directions of its equality test in the numerical envelope. -/
theorem classify (d : ℤ) (m l : ℕ) (j x H : ℤ) (hd : 25 ≤ d)
    (h : Envelope d m l j x H) :
    value (core d (l:ℤ) j x) H (m-l) ≤ optimum d m ∧
    (value (core d (l:ℤ) j x) H (m-l) = optimum d m ↔ Wins d m l j x H) := by
  obtain ⟨hl, hml, hj, hjl, hcyc, hx, hxr, _, hc, h4, h6⟩ := h
  by_cases h2 : m = 2
  · have h' : l = 2 := by omega
    subst l
    subst m
    have hj' : j = 1 ∨ j = 2 := by omega
    simpa [value, optimum, Wins] using two_no_leaves d j x hd hj'
  have hm : 3 ≤ m := by omega
  rw [optimum, if_neg h2]
  have hb : scoreS d (m-3) ≤ best d (m-3) := le_max_left _ _
  by_cases hl2 : l = 2
  · subst l
    have hj' : j = 1 ∨ j = 2 := by omega
    have hv := two_strict d j x H (m-3) hd hj' hc (fun he ↦ h4 rfl he (by omega))
    have hz := hv.trans_le hb
    rw [show m-2 = m-3+1 by omega]
    exact ⟨hz.le, iff_of_false hz.ne (by simp [Wins, h2])⟩
  by_cases hs : l = 3 ∧ j = 3
  · obtain ⟨rfl, rfl⟩ := hs
    have hroot : 0 < m-3 → RootAt d 3 x H := fun _ ↦ h6 rfl rfl (by omega)
    have hu := six_class d x H (m-3) hd hroot
    have hz : m-3 = 0 ↔ m = 3 := by omega
    simpa [Wins, h2, hm, hz] using hu
  have he : ((l-3 : ℕ):ℤ)+3 = ↑l := by omega
  have hne : l-3 ≠ 0 ∨ j ≠ 3 := by omega
  have h' : H ≤ core d (((l-3:ℕ):ℤ)+3) j x := by rw [he]; exact hc
  have hv := dominated_score d hd (l-3) (m-l) j x H hj (by omega) (by omega) hne h'
  rw [he, show l-3+(m-l) = m-3 by omega] at hv
  have hz := hv.trans_le hb
  refine ⟨hz.le, iff_of_false hz.ne ?_⟩
  rintro (⟨u,_⟩ | ⟨_,hl3,hj3,_⟩)
  · exact h2 u
  · exact hs ⟨hl3,hj3⟩

theorem balanced_ok (d : ℤ) (hd : 25 ≤ d) :
    Envelope d 2 2 2 (balanced d) 0 := by
  have h := mid_split d
  have h0 : 0 ≤ core d 2 2 (balanced d) := by
    unfold balanced core A2 B2
    generalize mid d = t at h ⊢
    rcases h with he | he <;> subst d <;> linarith only [hd, sq_nonneg t]
  constructor <;> first | exact h0 | unfold balanced; omega | omega

theorem centers_ok (d x : ℤ) (m : ℕ) (hd : 25 ≤ d) (hm : 3 ≤ m)
    (hx : x = mid d ∨ x = mid d-1) :
    Envelope d m 3 3 x (hub d 3 3 x) := by
  have hs := mid_split d
  have hl : 1 ≤ x := by omega
  have hr : 1 ≤ d-3-x := by omega
  have h0 : 0 ≤ hub d 3 3 x := by
    unfold hub
    have := show 0 < x by omega
    have := show 0 < d-3-x by omega
    norm_num [A2, B2]
    positivity
  have hu : hub d 3 3 x ≤ core d 3 3 x := by
    unfold hub core A2 B2
    generalize mid d = t at hs hx
    rcases hs with he | he <;> subst d <;>
      rcases hx with h | h <;> subst x <;> linarith only [hd, sq_nonneg t]
  constructor
  · decide
  · exact hm
  · decide
  · decide
  · decide
  · omega
  · omega
  · exact h0
  · exact hu
  · intro h
    contradiction
  · exact fun _ _ _ ↦ Or.inl rfl

/-- The bound is attained without using any uncontrolled root type. -/
theorem achieved (d : ℤ) (m : ℕ) (hd : 25 ≤ d) (hm : 2 ≤ m) :
    ∃ (l : ℕ) (j x H : ℤ), Envelope d m l j x H ∧
      value (core d (l:ℤ) j x) H (m-l) = optimum d m := by
  by_cases h : m = 2
  · subst m
    exact ⟨2, 2, balanced d, 0, balanced_ok d hd, by simp [value, optimum]⟩
  have hm3 : 3 ≤ m := by omega
  rw [optimum, if_neg h]
  rcases max_choice (scoreS d (m-3)) (scoreT d (m-3)) with eq | eq
  · exact ⟨3, 3, mid d, hub d 3 3 (mid d), centers_ok d _ m hd hm3 (Or.inl rfl), eq.symm⟩
  · exact ⟨3, 3, mid d-1, hub d 3 3 (mid d-1), centers_ok d _ m hd hm3 (Or.inr rfl),
      eq.symm⟩

/-- The two odd-diameter ties have different maximum distances from their cycle. -/
theorem depth_gap (d : ℤ) (hd : 25 ≤ d) (ho : d = 2*mid d+1) :
    max 1 (max (mid d) (d-3-mid d)) =
      max 1 (max (mid d-1) (d-3-(mid d-1))) + 1 := by
  omega

end Diameter102
