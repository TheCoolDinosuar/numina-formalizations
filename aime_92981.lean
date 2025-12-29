import Mathlib

open Complex Set
open scoped BigOperators

/- For how many positive integers $n$ less than or equal to $1000$ is $(\sin t + i \cos t)^n = \sin nt + i \cos nt$ true for all real $t$? -/
theorem algebra_92981 :
  {n : ℕ | n ≤ 1000 ∧ ∀ t : ℝ, (sin t + I * cos t)^n = sin (n * t) + I * cos (n * t)}.ncard = 250 := by 
  have four_div_n (n : ℕ) : (∀ t : ℝ, (sin t + I * cos t)^n = sin (n * t) + I * cos (n * t)) → 4 ∣ n := by
    have exp_form (t : ℝ) : sin t + I * cos t = I * exp (-t * I) := by sorry
    have exp_form' (t : ℝ) : sin (n*t) + I * cos (n*t) = I * exp (-(n*t) * I) := by sorry
    intro hn
    simp [exp_form, exp_form'] at hn
    rw [mul_pow] at hn
  sorry
