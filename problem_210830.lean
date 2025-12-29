import Mathlib

-- A certain quadratic is always positive if b ≠ 0
lemma l_quadratic_pos {x b : ℤ} : (x ≠ 0 ∨ b ≠ 0) → x ^ 2 + b * x + b ^ 2 > 0 := by 
  intro hxb
  -- Casework on sign of b
  have : b * x < 0 ∨ b * x = 0 ∨ b * x > 0 := Int.lt_trichotomy (b * x) 0
  rcases this with h | h | h
  · -- Case when b * x < 0
    calc
      0 ≤ x ^ 2 + 2 * x * b + b ^ 2 := by rw [← add_sq]; nlinarith
      _ < x ^ 2 + b * x + b ^ 2 := by nlinarith
  · -- Case when b * x = 0
    rw [h]
    -- Either x or b is nonzero
    rcases hxb with hx | hb
    · have : x ^ 2 > 0 := sq_pos_iff.mpr hx
      nlinarith
    have : b ^ 2 > 0 := sq_pos_iff.mpr hb
    nlinarith
  -- Case when b * x < 0
  calc
    0 ≤ x ^ 2 - 2 * x * b + b ^ 2 := by rw [← sub_sq]; nlinarith
    _ < x ^ 2 + b * x + b ^ 2 := by nlinarith

/- Let's determine the integers $a$ and $b$ if $a^{4}+(a+b)^{4}+b^{4}$ is a perfect square. -/
theorem number_theory_210830 {a b : ℤ} (h : ∃ k, k^2 = a^4 + (a + b)^4 + b^4) :
    a = 0 ∧ b = 0 := by
  -- Introduce k
  rcases h with ⟨k, hk⟩
  -- Rewrite the expression as 2 * x ^ 2
  have k_sq : k ^ 2 = 2 * ((a + b) ^ 2 - a * b) ^ 2 := by linarith
  -- Show that k must be 0 by considering number of 2s in the factorization
  have key : ((a + b) ^ 2 - a * b) ^ 2 = 0 := by 
    by_contra h
    -- A square has an even number of 2s
    have even_fact : Even (factorization (((a + b) ^ 2 - a * b) ^ 2) 2) := by
      rw [factorization_pow]
      simp
    -- So the RHS has an odd number of 2s
    have odd_fact : Odd (factorization (2 * ((a + b) ^ 2 - a * b) ^ 2) 2) := by
      rw [factorization_mul (by norm_num) h]
      simp
      rw [show (factorization (2 : ℤ)) 2 = 1 by sorry]
      exact Even.one_add even_fact
    -- But we should have an even number of 2s
    have : Even (factorization (k ^ 2) 2) := by
      rw [factorization_pow]
      simp
    rw [k_sq] at this
    -- Derive a contradiction
    rw [← Nat.not_even_iff_odd] at odd_fact
    tauto
  have hab : a ^ 2 + a * b + b ^ 2 = 0 := by 
    -- (a + b) ^ 2 - a * b must be zero as well
    nlinarith
  -- Now use contradiction
  have quad_pos : _ := Function.mt (@l_quadratic_pos a b)
  push_neg at quad_pos
  apply quad_pos
  linarith
