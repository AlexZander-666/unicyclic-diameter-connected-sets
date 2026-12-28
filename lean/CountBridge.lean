import Classification

/-! # From the counting identities to the integer envelope

These lemmas check the algebra after the indicated combinatorial partitions.
They do not assert that those partitions have been constructed in Lean.
-/

namespace Diameter102

theorem pull_strict (D E a b : ℤ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    D + E + a*b < D-a + (E-b) + 1 + 2*a*b := by
  linarith only [mul_pos (show 0 < a-1 by omega) (show 0 < b-1 by omega)]

theorem move_strict (P Q : ℤ) (a b : ℕ) (hp : 0 < P) (hq : 0 < Q)
    (ha : 0 < a) (hb : 0 < b) :
    P * 2^a + Q * 2^b < max (P + Q * 2^(a+b)) (P * 2^(a+b) + Q) := by
  rw [pow_add]
  have ha' := gain_pos a ha
  have hb' := gain_pos b hb
  rcases le_total P Q with h | h
  · apply lt_of_lt_of_le _ (le_max_left ..)
    have hbq : 0 < 2^b * Q - P := by linarith only [h, mul_pos hb' hq]
    linarith only [mul_pos ha' hbq]
  · apply lt_of_lt_of_le _ (le_max_right ..)
    have hap : 0 < 2^a * P - Q := by linarith only [h, mul_pos ha' hp]
    linarith only [mul_pos hb' hap]

theorem core_partition (d l j x : ℤ) :
    let r := d-j-x
    let g := j+l
    core d l j x = 4*(x*(x+1)+r*(r+1)) + 8*(g^2-g+1) +
      4*(x+r)*A2 l j + 4*x*r*B2 l j := by
  dsimp [core, A2, B2]
  ring

theorem coincident_contacts (l : ℤ) : B2 l 0 = A2 l 0 := by
  unfold A2 B2
  ring

/-- Twice the number of cycle sets through three specified points expressed by gaps. -/
def gaps (a b c : ℤ) := 2 + a*(a-1) + b*(b-1) + c*(c-1)

theorem equal_arcs (q z : ℤ) :
    gaps z (2*q-z) 0 = A2 q q - 2*z*(2*q-z) ∧
    gaps (q-z) (q+z) 0 = B2 q q + 2*z^2 ∧
    gaps z (q-z) q = B2 q q - 2*z*(q-z) := by
  unfold gaps A2 B2
  refine ⟨?_,?_,?_⟩ <;> ring

theorem leaf_scale (C H : ℤ) (k : ℕ) :
    8*((C-H) + 2^k*H + (k:ℤ)) = value (8*C) (8*H) k := by
  unfold value
  ring

/-- C and H are unscaled counts. The two premises are the interfaces to the
paper's graph argument, not axioms about graphs. -/
theorem compare_counts (d : ℤ) (m l : ℕ) (j x C H : ℤ) (hd : 25 ≤ d)
    (he : Envelope d m l j x (8*H)) (hc : 8*C = core d (l:ℤ) j x) :
    let k := m-l
    let v := (C-H) + 2^k * H + (k:ℤ)
    8*v ≤ optimum d m ∧ (8*v = optimum d m ↔ Wins d m l j x (8*H)) := by
  dsimp only
  rw [leaf_scale, hc]
  exact classify d m l j x (8*H) hd he

/-- A non-contact root on the six-cycle is strictly suboptimal with any positive
number of leaves, independent of contact eligibility on that particular core. -/
theorem off_strict (d x z : ℤ) (k : ℕ) (hd : 25 ≤ d) (hk : 0 < k)
    (hz : 0 < z) (hzq : z < 3) (hr : 0 ≤ d-3-x) (hl : d-3-x ≤ x) :
    value (core d 3 3 x) (arcRoot d 3 x z) k < best d k := by
  apply lt_of_lt_of_le _ (contact_class d x k).1
  have h := arc_strict d 3 x z hd (by decide) hz hzq hr hl
  unfold value
  linarith only [mul_lt_mul_of_pos_left h (gain_pos k hk)]

/-- Check the first and second tail bounds and the contact eccentricity expression
for the two potential six-cycle centres. -/
theorem center_distances (d x : ℤ) (hd : 25 ≤ d)
    (hx : x = mid d ∨ x = mid d-1) :
    1 ≤ x ∧ 1 ≤ d-3-x ∧ max x (d-x) ≤ d-1 ∧ max x (d-3-x)+3 ≤ d := by
  have := mid_split d
  omega

/-- The two-leaf tie has opposite strict signs at its immediate neighbours. -/
theorem adjacent_orders (d : ℤ) (ho : d = 2*mid d+1) :
    scoreT d 1 = scoreS d 1 + 32 ∧ scoreT d 2 = scoreS d 2 ∧
    scoreS d 3 = scoreT d 3 + 64 := by
  rw [odd_switch d 1 ho, odd_switch d 2 ho, odd_switch d 3 ho]
  norm_num
  omega

end Diameter102
