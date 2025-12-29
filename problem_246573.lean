import Mathlib

open Polynomial

set_option maxHeartbeats 1000000

/- 5.9 Expand the expression $\left(x^{7}+x^{5}+1\right)^{20}$ and combine like terms, to get a polynomial. Find the coefficients of $x^{17}$ and $x^{18}$ in this polynomial. -/
theorem algebra_246573 (f : Polynomial ℤ) (hf : f = (X^7 + X^5 + 1)^20) :
    f.coeff 17 = 3420 ∧ f.coeff 18 = 0 := by
  subst f
  -- Expand f
  ring
  simp
  -- Find coefficient of a constant
  rw [coeff_one, coeff_one]
  simp



