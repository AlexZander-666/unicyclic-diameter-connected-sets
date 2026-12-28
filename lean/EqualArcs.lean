import CoreBounds

/-! # The possible root positions and the four-cycle competitors -/

namespace Diameter102

/-- A non-contact point at distance z along either arc from the first contact. -/
def arcRoot (d q x z : ℤ) :=
  4 * A2 q q + 4*x*(A2 q q - 2*z*(2*q-z)) +
    4*(d-q-x)*(B2 q q + 2*z^2) + 4*x*(d-q-x)*(B2 q q - 2*z*(q-z))

/-- A point of the first tail at distance p from the cycle. -/
def tailRoot (d q x p : ℤ) :=
  4*(x-p+1)*(2*p + A2 q q + B2 q q * (d-q-x))

/-- Positive-leaf roots after reflection: contact first, longer tail first for an
interior cycle root, or the root's own tail first. Endpoint roots are excluded. -/
def RootAt (d q x H : ℤ) : Prop :=
  H = hub d q q x ∨
  (∃ z : ℤ, 0 < z ∧ z < q ∧ 0 ≤ d-q-x ∧ d-q-x ≤ x ∧ H = arcRoot d q x z) ∨
  (∃ p : ℤ, 1 ≤ p ∧ p < x ∧ H = tailRoot d q x p)

theorem arc_strict (d q x z : ℤ) (hd : 25 ≤ d) (hq : q ≤ 3)
    (hz : 0 < z) (hzq : z < q) (hr : 0 ≤ d-q-x) (hl : d-q-x ≤ x) :
    arcRoot d q x z < hub d q q x := by
  have hx : 0 < x := by omega
  have hqz : 0 < q-z := by omega
  have hb : 0 ≤ x-(d-q-x) := by omega
  have h : 0 < 8*z*(2*x*(q-z) + (x-(d-q-x))*z + x*(d-q-x)*(q-z)) := by
    positivity
  unfold arcRoot hub
  linarith only [h]

theorem shift (d q x p : ℤ) :
    tailRoot d q x p = hub d q q (x-p) - 4*(B2 q q-2)*p*(x-p+1) := by
  unfold tailRoot hub
  ring

theorem four_square (d x : ℤ) :
    3 * hub d 2 2 x = 2*(3*d+4)^2 - 2*(6*x-3*d+2)^2 := by
  unfold hub A2 B2
  ring

theorem four_bound (d x : ℤ) (hd : 25 ≤ d) :
    hub d 2 2 x ≤ 2*(3*d^2 + 12*d + 13) := by
  linarith only [hd, four_square d x, sq_nonneg (6*x-3*d+2)]

theorem four_root (d x H : ℤ) (hd : 25 ≤ d) (h : RootAt d 2 x H) :
    H ≤ 2*(3*d^2 + 12*d + 13) := by
  rcases h with h | ⟨z, hz, hzq, hr, hl, h⟩ | ⟨p, hp, hpx, h⟩
  · rw [h]
    exact four_bound d x hd
  · rw [h]
    exact (arc_strict d 2 x z hd (by decide) hz hzq hr hl).le.trans (four_bound d x hd)
  · rw [h, shift]
    apply le_trans _ (four_bound d (x-p) hd)
    exact sub_le_self _ (mul_nonneg (mul_nonneg (by decide) (by omega)) (by omega))

theorem two_bounds (d j x H : ℤ) (hd : 25 ≤ d) (hj : j = 1 ∨ j = 2)
    (hc : H ≤ core d 2 j x) (hu : j = 2 → RootAt d 2 x H) :
    core d 2 j x ≤ 2*(4*d^2+14*d+8) ∧ H ≤ 2*(3*d^2+12*d+13) := by
  have hf := core_le d 2 j x
  rcases hj with rfl | rfl
  · norm_num [cap, A2, B2] at hf
    constructor <;> linarith only [hf, hc, hd, sq_nonneg d]
  · refine ⟨?_, four_root d x H hd (hu rfl)⟩
    norm_num [cap, A2, B2] at hf
    linarith only [hf]

/-- At m = 3 + k the shorter core carries k+1 additional leaves. -/
theorem two_strict (d j x H : ℤ) (k : ℕ) (hd : 25 ≤ d) (hj : j = 1 ∨ j = 2)
    (hc : H ≤ core d 2 j x) (hu : j = 2 → RootAt d 2 x H) :
    value (core d 2 j x) H (k+1) < scoreS d k := by
  obtain ⟨hc', hh⟩ := two_bounds d j x H hd hj hc hu
  obtain ⟨hr, hs, _⟩ := S_bounds d hd
  have hb : core d 2 j x + H + 8 < baseS d := by
    linarith only [hs, hc', hh, hd, sq_nonneg (d-25)]
  have ht : 0 ≤ rootS d - 2*H := by
    linarith only [hr, hh, hd, sq_nonneg (d-25)]
  have hv := mul_nonneg (gain_nonneg k) ht
  unfold scoreS value
  rw [pow_succ, Int.natCast_succ]
  linarith only [hv, hb]

/-- The optimum tail length at m=2, choosing the reflection of Q at odd d. -/
def balanced (d : ℤ) := d - mid d - 2

theorem two_no_leaves (d j x : ℤ) (hd : 25 ≤ d) (hj : j = 1 ∨ j = 2) :
    core d 2 j x ≤ core d 2 2 (balanced d) ∧
    (core d 2 j x = core d 2 2 (balanced d) ↔
      j = 2 ∧ (x = balanced d ∨ x = mid d)) := by
  have hf := core_le d 2 j x
  have hp := mid_split d
  unfold balanced
  generalize mid d = t at hp ⊢
  rcases hj with rfl | rfl
  · suffices h : core d 2 1 x < core d 2 2 (d-t-2) by
      exact ⟨h.le, iff_of_false h.ne (by omega)⟩
    norm_num [cap, A2, B2] at hf
    rcases hp with hp | hp <;> subst d <;> unfold core A2 B2 <;>
      unfold core A2 B2 at hf <;> linarith only [hd, hf, sq_nonneg t]
  · by_cases hx : x = d-t-2 ∨ x = t
    · have he : core d 2 2 x = core d 2 2 (d-t-2) := by
        rcases hx with h | h <;> rw [h]
        unfold core A2 B2
        ring
      exact ⟨he.le, iff_of_true he ⟨rfl, hx⟩⟩
    · have hprod : 0 < (x-t)*(x-(d-t-2)) := by
        by_cases h : x < t
        · exact mul_pos_of_neg_of_neg (by omega) (by omega)
        · exact mul_pos (by omega) (by omega)
      have he : core d 2 2 x < core d 2 2 (d-t-2) := by
        unfold core A2 B2
        linarith only [hprod]
      exact ⟨he.le, iff_of_false he.ne (fun h ↦ hx h.2)⟩

end Diameter102
