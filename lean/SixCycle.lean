import EqualArcs

/-! # The competing six-cycles, including both zero-leaf orientations -/

namespace Diameter102

/-- The other centre is a reflected zero-leaf optimum for even d. For odd d
it gives Y at k=0 and S' when k>0. -/
def scoreT (d : ℤ) (k : ℕ) :=
  value (core d 3 3 (mid d-1)) (hub d 3 3 (mid d-1)) k

def best (d : ℤ) (k : ℕ) := max (scoreS d k) (scoreT d k)

def Selected (d : ℤ) (k : ℕ) (x : ℤ) : Prop :=
  (x = mid d ∧ (d = 2*mid d + 2 ∨ 2 ≤ k)) ∨
  (x = mid d-1 ∧ (k = 0 ∨ (d = 2*mid d+1 ∧ k ≤ 2)))

theorem odd_shift (d x : ℤ) (ho : d = 2*mid d + 1) :
    core d 3 3 x = baseS d - 48*(x-mid d)*(x-mid d+2) ∧
    hub d 3 3 x = rootS d - 8*(x-mid d)*(7*(x-mid d)+5) := by
  unfold baseS rootS core hub A2 B2
  generalize mid d = t at ho ⊢
  subst d
  constructor <;> ring

theorem even_shift (d x : ℤ) (he : d = 2*mid d + 2) :
    core d 3 3 x = baseS d - 48*(x-mid d)*(x-mid d+1) ∧
    hub d 3 3 x = rootS d - 8*(x-mid d)*(7*(x-mid d)-2) := by
  unfold baseS rootS core hub A2 B2
  generalize mid d = t at he ⊢
  subst d
  constructor <;> ring

theorem odd_switch (d : ℤ) (k : ℕ) (ho : d = 2*mid d+1) :
    scoreT d k = scoreS d k + 64 - 16 * (2:ℤ)^k := by
  obtain ⟨hc,hh⟩ := odd_shift d (mid d-1) ho
  unfold scoreT scoreS value
  rw [hc,hh]
  ring

theorem even_switch (d : ℤ) (k : ℕ) (he : d = 2*mid d+2) :
    scoreT d k = scoreS d k - 72 * ((2:ℤ)^k-1) := by
  obtain ⟨hc,hh⟩ := even_shift d (mid d-1) he
  unfold scoreT scoreS value
  rw [hc,hh]
  ring

theorem power_ranges (k : ℕ) :
    (k = 0 ∧ (2:ℤ)^k = 1) ∨ (k = 1 ∧ (2:ℤ)^k = 2) ∨
    (k = 2 ∧ (2:ℤ)^k = 4) ∨ (3 ≤ k ∧ 8 ≤ (2:ℤ)^k) := by
  rcases Nat.lt_or_ge k 3 with h | h
  · interval_cases k <;> norm_num
  · right; right; right
    exact ⟨h, pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) h⟩

theorem gain_pos (k : ℕ) (hk : 0 < k) : 0 < (2:ℤ)^k-1 := by
  have h := power_ranges k
  omega

theorem switch (d : ℤ) (k : ℕ) :
    (scoreS d k = best d k ↔ d = 2*mid d+2 ∨ 2 ≤ k) ∧
    (scoreT d k = best d k ↔ k = 0 ∨ (d = 2*mid d+1 ∧ k ≤ 2)) := by
  have hl : ∀ a b : ℤ, a = max a b ↔ b ≤ a := by
    intro a b
    rw [eq_comm, max_eq_left_iff]
  have hr : ∀ a b : ℤ, b = max a b ↔ a ≤ b := by
    intro a b
    rw [eq_comm, max_eq_right_iff]
  unfold best
  rw [hl, hr]
  have h := power_ranges k
  rcases mid_split d with ho | he
  · have hh := odd_switch d k ho
    omega
  · have hh := even_switch d k he
    omega

theorem six_base_bound (d x : ℤ) : core d 3 3 x ≤ baseS d + 48 := by
  rcases mid_split d with ho | he
  · linarith only [(odd_shift d x ho).1, sq_nonneg (x-mid d+1)]
  · linarith only [(even_shift d x he).1, int_pair_nonneg (x-mid d+1)]

theorem six_hub_strict (d x : ℤ) (hx : x ≠ mid d) : hub d 3 3 x < rootS d := by
  rcases mid_split d with ho | he
  · have h : 0 < (x-mid d)*(7*(x-mid d)+5) := by
      by_cases hz : x < mid d
      · exact mul_pos_of_neg_of_neg (by omega) (by omega)
      · exact mul_pos (by omega) (by omega)
    linarith only [h, (odd_shift d x ho).2]
  · have h : 0 < (x-mid d)*(7*(x-mid d)-2) := by
      by_cases hz : x < mid d
      · exact mul_pos_of_neg_of_neg (by omega) (by omega)
      · exact mul_pos (by omega) (by omega)
    linarith only [h, (even_shift d x he).2]

theorem six_hub_bound (d x : ℤ) : hub d 3 3 x ≤ rootS d := by
  by_cases h : x = mid d
  · subst x
    exact le_rfl
  · exact (six_hub_strict d x h).le

theorem not_central (d x : ℤ) (k : ℕ) (hx : x ≠ mid d) (hx' : x ≠ mid d-1) :
    value (core d 3 3 x) (hub d 3 3 x) k < best d k := by
  have hs : scoreS d k ≤ best d k := le_max_left _ _
  have hn := six_hub_strict d x hx
  have hm := mul_le_mul_of_nonneg_left hn.le (gain_nonneg k)
  rcases mid_split d with ho | he
  · have hz : 0 ≤ (x-mid d)*(x-mid d+2) := by
      by_cases h : x < mid d
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have hc : core d 3 3 x ≤ baseS d := by linarith only [hz, (odd_shift d x ho).1]
    by_cases h : k = 0
    · subst k
      have ne : scoreS d 0 ≠ best d 0 := fun e ↦ by
        have u := (switch d 0).1.mp e
        omega
      apply lt_of_le_of_lt _ (lt_of_le_of_ne hs ne)
      simpa [scoreS, value] using hc
    · have hmul := mul_lt_mul_of_pos_left hn (gain_pos k (by omega))
      apply lt_of_lt_of_le _ hs
      unfold scoreS value
      linarith only [hmul, hc]
  · have hz : 0 < (x-mid d)*(x-mid d+1) := by
      by_cases h : x < mid d
      · exact mul_pos_of_neg_of_neg (by omega) (by omega)
      · exact mul_pos (by omega) (by omega)
    have hc : core d 3 3 x < baseS d := by linarith only [hz, (even_shift d x he).1]
    apply lt_of_lt_of_le _ hs
    unfold scoreS value
    linarith only [hm, hc]

theorem contact_class (d x : ℤ) (k : ℕ) :
    value (core d 3 3 x) (hub d 3 3 x) k ≤ best d k ∧
    (value (core d 3 3 x) (hub d 3 3 x) k = best d k ↔ Selected d k x) := by
  by_cases h : x = mid d
  · subst x
    change scoreS d k ≤ best d k ∧ (scoreS d k = best d k ↔ _)
    refine ⟨le_max_left .., ?_⟩
    rw [(switch d k).1]
    unfold Selected
    omega
  by_cases g : x = mid d-1
  · subst x
    change scoreT d k ≤ best d k ∧ (scoreT d k = best d k ↔ _)
    refine ⟨le_max_right .., ?_⟩
    rw [(switch d k).2]
    unfold Selected
    omega
  have a := not_central d x k h g
  exact ⟨a.le, iff_of_false a.ne (by unfold Selected; omega)⟩

theorem six_tail_strict (d x p : ℤ) (k : ℕ) (hk : 0 < k) (hp : 1 ≤ p) (hpx : p < x) :
    value (core d 3 3 x) (tailRoot d 3 x p) k < scoreS d k := by
  have hprod : 2 ≤ p*(x-p+1) := by
    have ha : 0 ≤ (p-1)*(x-p+1) := mul_nonneg (by omega) (by omega)
    linarith
  have ht : tailRoot d 3 x p ≤ rootS d - 96 := by
    rw [shift]
    norm_num [B2]
    linarith only [hprod, six_hub_bound d (x-p)]
  have hg := gain_pos k hk
  have hgg : 1 ≤ (2:ℤ)^k-1 := by omega
  have hm := mul_le_mul_of_nonneg_left ht hg.le
  unfold scoreS value
  linarith only [hm, hgg, six_base_bound d x]

theorem six_class (d x H : ℤ) (k : ℕ) (hd : 25 ≤ d)
    (hu : 0 < k → RootAt d 3 x H) :
    value (core d 3 3 x) H k ≤ best d k ∧
    (value (core d 3 3 x) H k = best d k ↔
      Selected d k x ∧ (k = 0 ∨ H = hub d 3 3 x)) := by
  have hc := contact_class d x k
  by_cases hk : k = 0
  · subst k
    simpa [value] using hc
  have hpos : 0 < k := by omega
  rcases hu hpos with h | ⟨z, hz, hzq, hr, hl, h⟩ | ⟨p, hp, hpx, h⟩
  · simpa [h] using hc
  · have hlt : H < hub d 3 3 x := h ▸ arc_strict d 3 x z hd (by decide) hz hzq hr hl
    have ha : value (core d 3 3 x) H k < best d k := by
      apply lt_of_lt_of_le _ hc.1
      unfold value
      linarith only [mul_lt_mul_of_pos_left hlt (gain_pos k hpos)]
    exact ⟨ha.le, iff_of_false ha.ne (by simp [hk, hlt.ne])⟩
  · have ha : value (core d 3 3 x) H k < best d k := by
      rw [h]
      exact (six_tail_strict d x p k hpos hp hpx).trans_le (le_max_left ..)
    refine ⟨ha.le, iff_of_false ha.ne ?_⟩
    rintro ⟨hs, h0 | he⟩
    · exact hk h0
    · rw [he, hc.2.mpr hs] at ha
      exact lt_irrefl _ ha

end Diameter102
