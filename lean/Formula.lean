import Main

namespace Diameter102.Graph

/-- Eight times the displayed answer. The factors 2, 2 and 8 clear quarters
in the core, rooted core and additive correction respectively. -/
def printed (d : ℤ) (m : ℕ) :=
  let e := d % 2
  let t := (d-1)/2
  if m = 2 then 2*(4*d^2+14*d+8-2*e)
  else 2*(8*d^2+18*d-2-6*(2*t-d+3)^2) +
    ((2:ℤ)^(m-3)-1)*2*(7*d^2+4*d-3*e) + 8*↑(m-3) +
    8*e*max 0 (8-(2:ℤ)^(m-2))

theorem printed_exact (d : ℤ) (m : ℕ) (hm : 2 ≤ m) :
    optimum d m = printed d m := by
  have hs := mid_split d
  unfold optimum printed
  dsimp only
  split
  · unfold balanced core A2 B2
    have ht : d % 2 = 1 ∨ d % 2 = 0 := by omega
    rcases ht with ht|ht <;> rw [ht] <;>
      generalize mid d = t at hs ⊢ <;> rcases hs with h|h <;>
      first | omega | subst d; ring
  · rw [show m-2 = m-3+1 by omega, pow_succ (2:ℤ) (m-3)]
    change best d (m-3) = 2*(8*d^2+18*d-2-6*(2*mid d-d+3)^2) + _ + _ + _
    rcases hs with ho|he
    · have he : d % 2 = 1 := by omega
      rw [he, best, odd_switch d _ ho]
      have H : scoreS d (m-3) = 2*(8*d^2+18*d-2-6*(2*mid d-d+3)^2) +
          ((2:ℤ)^(m-3)-1)*2*(7*d^2+4*d-3*1)+8*↑(m-3) := by
        unfold scoreS baseS rootS core hub value A2 B2
        generalize mid d = t at ho ⊢
        subst d
        ring
      rw [← H]
      omega
    · have he' : d % 2 = 0 := by omega
      rw [he',← (switch d _).1.mpr (Or.inl he)]
      unfold scoreS baseS rootS core hub value A2 B2
      generalize mid d = t at he ⊢
      subst d
      ring
end Diameter102.Graph
