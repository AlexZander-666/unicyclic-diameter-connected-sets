import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-! # Integer core counts for the fixed-diameter problem

All count variables are scaled by **eight** unless explicitly marked A2 or B2.
The objects here are the numerical parameters after the graph reduction.
No theorem in this file asserts that graphs have been formalized.
-/

namespace Diameter102

def A2 (l j : ℤ) := 2 + (l + j) * (l + j - 1)
def B2 (l j : ℤ) := 2 + l * (l - 1) + j * (j - 1)

/-- Eight times the count obtained by partitioning on the cycle intersection. -/
def core (d l j x : ℤ) :=
  4 * (d-j) * (d-j+1) + 8 * A2 l j - 8 + 4 * (d-j) * A2 l j +
    4 * (B2 l j - 2) * x * (d-j-x)

/-- Upper bound obtained by removing only the imbalance square. -/
def cap (d l j : ℤ) :=
  (B2 l j + 2) * (d-j)^2 + (4 * A2 l j + 4) * (d-j) + 8 * A2 l j - 8

def hub (d l j x : ℤ) := 4 * (x+1) * (A2 l j + B2 l j * (d-j-x))

def value (C H : ℤ) (k : ℕ) := C + ((2:ℤ)^k - 1) * H + 8 * (k : ℤ)

def mid (d : ℤ) := (d-1)/2

def baseS (d : ℤ) := core d 3 3 (mid d)
def rootS (d : ℤ) := hub d 3 3 (mid d)
def scoreS (d : ℤ) (k : ℕ) := value (baseS d) (rootS d) k

theorem mid_split (d : ℤ) : d = 2 * mid d + 1 ∨ d = 2 * mid d + 2 := by
  unfold mid
  omega

theorem square_identity (d l j x : ℤ) :
    core d l j x = cap d l j - (B2 l j - 2) * (2*x-(d-j))^2 := by
  unfold core cap
  ring

theorem int_pair_nonneg (z : ℤ) : 0 ≤ z * (z-1) := by
  rcases le_or_gt z 0 with hz | hz
  · exact mul_nonneg_of_nonpos_of_nonpos hz (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem core_le (d l j x : ℤ) : core d l j x ≤ cap d l j := by
  rw [square_identity]
  have hb : 0 ≤ B2 l j - 2 := by
    unfold B2
    linarith only [int_pair_nonneg j, int_pair_nonneg l]
  exact sub_le_self _ (mul_nonneg hb (sq_nonneg _))

theorem S_bounds (d : ℤ) (hd : 25 ≤ d) :
    2*(7*d^2+4*d-3) ≤ rootS d ∧ 2*(8*d^2+18*d-26) ≤ baseS d ∧
    rootS d ≤ baseS d := by
  unfold rootS baseS core hub A2 B2
  have hs := mid_split d
  generalize mid d = t at hs ⊢
  rcases hs with eq | eq <;> subst d <;>
    refine ⟨?_,?_,?_⟩ <;> linarith only [hd, sq_nonneg t]

/-- Eight-scaled majorant, only used for l at least six. -/
def upper (d l : ℤ) :=
  2 * ((l^2-l+2)*d^2 + (8*l^2-4*l+6)*d + 16*l^2-8*l+4)

theorem cap_upper (d l j : ℤ) (hj : 0 ≤ j) (hjl : j ≤ l) (hjd : j ≤ d) :
    cap d l j ≤ upper d l := by
  have hA : A2 l j ≤ 4*l^2 - 2*l + 2 := by
    unfold A2
    have v : 0 ≤ (l-j)*(3*l+j-1) := by
      by_cases hz : j = l
      · rw [hz, sub_self, zero_mul]
      · exact mul_nonneg (by omega) (by omega)
    linarith
  have hB : B2 l j ≤ 2*l^2 - 2*l + 2 := by
    unfold B2
    have v : 0 ≤ (l-j)*(l+j-1) := by
      by_cases hz : j = l
      · rw [hz, sub_self, zero_mul]
      · exact mul_nonneg (by omega) (by omega)
    linarith
  have ha0 : 0 ≤ 4*(4*l^2-2*l+2)+4 := by nlinarith [int_pair_nonneg l]
  have hb0 : 0 ≤ 2*l^2-2*l+2+2 := by linarith [int_pair_nonneg l]
  have hsq : (d-j)^2 ≤ d^2 := by nlinarith
  have r₁ := mul_le_mul (show B2 l j + 2 ≤ 2*l^2-2*l+2+2 by linarith only [hB])
    hsq (sq_nonneg _) hb0
  have r₂ := mul_le_mul (show 4*A2 l j+4 ≤ 4*(4*l^2-2*l+2)+4 by linarith only [hA])
    (show d-j ≤ d by omega) (by omega) ha0
  unfold cap upper
  linarith only [r₁, r₂, hA]

theorem upper_step (d l : ℤ) (hd : 25 ≤ d) (hl : 6 ≤ l) :
    upper d (l+1) < 2 * upper d l := by
  have h₁ : 0 ≤ l^2-3*l+2 := by nlinarith
  have h₂ : 0 ≤ 8*l^2-20*l+2 := by nlinarith
  have h₃ : 0 < 16*l^2-40*l-4 := by nlinarith
  unfold upper
  linarith only [mul_nonneg h₁ (sq_nonneg d), mul_nonneg h₂ (show 0 ≤ d by omega), h₃]

theorem long_upper (d : ℤ) (hd : 25 ≤ d) (a : ℕ) (ha : 3 ≤ a) :
    upper d (↑a + 3) < 2 ^ a * rootS d := by
  induction a, ha using Nat.le_induction with
  | base =>
    have h := (S_bounds d hd).1
    norm_num [upper]
    linarith only [h, hd, sq_nonneg (d-25)]
  | succ a ha ih =>
    rw [Int.natCast_succ, add_right_comm (↑a : ℤ) 1 3, pow_succ']
    have h := upper_step d (↑a+3) hd (by omega)
    linarith only [h, ih]

theorem short_cap (d : ℤ) (hd : 25 ≤ d) (a : ℕ) (ha : a ≤ 2)
    (j : ℤ) (hj : 0 ≤ j) (hjl : j ≤ ↑a+3) (hne : a ≠ 0 ∨ j ≠ 3) :
    cap d (↑a+3) j < 2 ^ a * rootS d := by
  have h := (S_bounds d hd).1
  have hs := sq_nonneg (d-25)
  interval_cases a <;> norm_num at hjl hne ⊢ <;> interval_cases j <;>
    first | omega | (norm_num [cap, A2, B2]; linarith only [hd, hs, h])

theorem dominated_core (d : ℤ) (hd : 25 ≤ d) (a : ℕ)
    (j x : ℤ) (hj : 0 ≤ j) (hjl : j ≤ ↑a+3) (hjd : j ≤ d)
    (hne : a ≠ 0 ∨ j ≠ 3) :
    core d (↑a+3) j x < 2 ^ a * rootS d := by
  have hcore := core_le d ((a:ℤ)+3) j x
  suffices h : cap d (↑a+3) j < 2 ^ a * rootS d from hcore.trans_lt h
  rcases le_or_gt 3 a with h | h
  · have hc := cap_upper d ((a:ℤ)+3) j hj hjl hjd
    exact hc.trans_lt (long_upper d hd a h)
  · exact short_cap d hd a (by omega) j hj hjl hne

theorem gain_nonneg (k : ℕ) : 0 ≤ (2 : ℤ)^k - 1 :=
  sub_nonneg.mpr (one_le_pow₀ (by decide))

/-- A strict comparison for all other cores of added length at least three.
The leaf count k may be zero.  For any actual root, H ≤ C by inclusion. -/
theorem dominated_score (d : ℤ) (hd : 25 ≤ d) (a k : ℕ)
    (j x H : ℤ) (hj : 0 ≤ j) (hjl : j ≤ ↑a+3) (hjd : j ≤ d)
    (hne : a ≠ 0 ∨ j ≠ 3) (hh : H ≤ core d (↑a+3) j x) :
    value (core d (↑a+3) j x) H k < scoreS d (a+k) := by
  have hc := dominated_core d hd a j x hj hjl hjd hne
  have ht := mul_nonneg (gain_nonneg k) (sub_nonneg.mpr (le_trans hh hc.le))
  have ha : 0 ≤ (↑a : ℤ) := by omega
  unfold scoreS value
  rw [pow_add, Nat.cast_add]
  linarith only [ht, hc, ha, (S_bounds d hd).2.2]

end Diameter102
