import Mathlib

open Real Set
open scoped BigOperators

-- Square of square of negative number
lemma l_sqrt_sq_eq_neg {x : ℝ} (hx : x < 0) : √ (x ^ 2) = -x := by 
  refine sqrt_eq_cases.mpr ?_
  left
  constructor
  · ring
  · linarith

-- If a ^ 2 + b ^ 2 = 0, then a = 0 and b = 0
lemma l_sum_sq_eq_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  -- Use contradiction
  by_contra hab
  rw [not_and_or] at hab
  push_neg at hab
  -- Either a or b is not zero, derive a contradiction in each case
  cases hab with
  | inl h => 
    have : a ^ 2 > 0 := pow_two_pos_of_ne_zero h
    nlinarith
  | inr h =>
    have : b ^ 2 > 0 := pow_two_pos_of_ne_zero h
    nlinarith

-- We can do a trig sub on sin and cos
lemma l_trig_sub {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0): ∃ θ, cos θ = a / √(a ^ 2 + b ^ 2) ∧ sin θ = b / √(a ^ 2 + b ^2) := by
  -- Size bound
  have bound : |b / √(a ^ 2 + b ^ 2)| ≤ 1 := by
    refine (sq_le_one_iff_abs_le_one (b / √(a ^ 2 + b ^ 2))).mp ?_
    rw [div_pow, div_le_one (by positivity), sq_sqrt (by positivity)]
    nlinarith
  have bound' : |-b / √(a ^ 2 + b ^ 2)| ≤ 1 := by rw [← neg_div', abs_neg]; tauto
  rw [abs_le] at bound
  rw [abs_le] at bound'
  cases (lt_or_ge a 0) with
  | inl ha =>
    use π - arcsin (b / √(a ^ 2 + b ^ 2))
    -- Expand trig functions
    rw [cos_pi_sub, sin_pi_sub]
    rw [cos_arcsin, sin_arcsin bound.1 bound.2]
    -- Simplify
    rw [div_pow, sq_sqrt (by nlinarith), ← div_self h, div_sub_div_same, add_sub_cancel_right, sqrt_div (by nlinarith), l_sqrt_sq_eq_neg ha]
    simp
    ring
  | inr ha => 
    use arcsin (b / √(a ^ 2 + b ^ 2))
    -- Expand trig functions
    rw [cos_arcsin, sin_arcsin bound.1 bound.2]
    rw [div_pow, sq_sqrt (by nlinarith), ← div_self h, div_sub_div_same, add_sub_cancel_right, sqrt_div (by nlinarith), sqrt_sq (by linarith)]
    simp

-- Simplify sin x - cos x
lemma l_sin_sub_cos {x : ℝ} : sin x - cos x = √2 * sin (x - π / 4) := by
  -- Expand using sin subtraction formula
  rw [sin_sub, sin_pi_div_four, cos_pi_div_four, mul_comm (sin x), mul_comm (cos x), mul_sub, ← mul_assoc, ← mul_assoc]
  rw [← mul_div_assoc, ← pow_two, sq_sqrt (by norm_num), div_self (by norm_num), one_mul, one_mul]


/- Example 8 Given that $a, b, A, B$ are all real numbers, if for all real numbers $x$, we have $f(x)=1- a \cos x - b \sin x - A \cos 2x - B \sin 2x \geqslant 0$, prove: $a^{2}+b^{2} \leqslant 2, A^{2}+B^{2} \leqslant 1$. -/
theorem inequalities_279159 (a b A B : ℝ)
    (h : ∀ x : ℝ, 1 - a * cos x - b * sin x - A * cos (2 * x) - B * sin (2 * x) ≥ 0) :
    a^2 + b^2 ≤ 2 ∧ A^2 + B^2 ≤ 1 := by
  -- First we take care of the case a ^ 2 + b ^ 2 or A ^ 2 + B ^ 2 being 0
  have h₀ : a ^ 2 + b ^ 2 = 0 ∨ 0 < a ^ 2 + b ^ 2 := Or.symm (LE.le.gt_or_eq (by nlinarith))
  have h₁ : A ^ 2 + B ^ 2 = 0 ∨ 0 < A ^ 2 + B ^ 2 := Or.symm (LE.le.gt_or_eq (by nlinarith))
  cases h₀ with
  | inl h₀  => 
    -- If a ^ 2 + b ^ 2 = 0, then both of them is zero
    have hab : a = 0 ∧ b = 0 := l_sum_sq_eq_zero h₀
    constructor
    · -- The first desired inequality is trivial
      linarith
    · rw [hab.1, hab.2] at h
      -- Simplify the given condition
      conv at h =>
        intro x
        simp only [zero_mul, sub_zero]
        rw [ge_iff_le, sub_sub, sub_nonneg]
      -- Casework on the value of A ^ 2 + B ^ 2
      cases h₁ with
      | inl h₁ => 
        have hAB : A = 0 ∧ B = 0 := l_sum_sq_eq_zero h₁
        linarith
      | inr h₁ =>
        -- Use trig sub
        rcases @l_trig_sub A B (by linarith) with ⟨θ, hθ⟩
        repeat rw [eq_div_iff_mul_eq (by positivity)] at hθ
        -- Rewrite h in terms of the trig sub
        rw [hθ.1.symm] at h
        nth_rw 2 [hθ.2.symm] at h
        conv at h =>
          intro x
          lhs
          congr <;> rw [mul_assoc, mul_comm, mul_assoc]
        -- Use cos subtraction identity
        conv at h =>
          intro x
          rw [← mul_add, ← cos_sub]
        -- Use θ / 2 at h to force what we want to appear
        specialize h (θ / 2)
        conv at h =>
          rw [mul_div_cancel₀ θ (by norm_num)]
          simp
        tauto
  -- Case when a ^ 2 + b ^ 2 is positive
  | inr h₀ =>
    cases h₁ with
    -- The case when A ^ 2 + B ^ 2 = 0
    | inl h₁ =>
      have hAB : A = 0 ∧ B = 0 := l_sum_sq_eq_zero h₁
      constructor
      · -- Using hAB, we rewrite h
        rw [hAB.1, hAB.2] at h
        conv at h =>
          intro x
          simp only [zero_mul, sub_zero]
          rw [ge_iff_le, sub_sub, sub_nonneg]
        -- Use trig sub
        rcases @l_trig_sub a b (by linarith) with ⟨θ, hθ⟩
        repeat rw [eq_div_iff_mul_eq (by positivity)] at hθ
        -- Rewrite h in terms of the trig sub
        rw [hθ.1.symm] at h
        nth_rw 2 [hθ.2.symm] at h
        conv at h =>
          intro x
          lhs
          congr <;> rw [mul_assoc, mul_comm, mul_assoc]
        -- Use cos subtraction identity
        conv at h =>
          intro x
          rw [← mul_add, ← cos_sub]
        -- Use θ / 2 at h to force what we want to appear
        specialize h θ
        simp at h
        linarith
      · -- Proving A ^ 2 + B ^ 2 ≤ 1 is trivial when both are 0
        linarith
    -- The case when neither sum of squares vanishes
    | inr h₁ => 
      -- Trig sub on both a, b and A, B
      rcases @l_trig_sub a b (by linarith) with ⟨θ, hθ⟩
      rcases @l_trig_sub A B (by linarith) with ⟨φ, hφ⟩
      repeat rw [eq_div_iff_mul_eq (by positivity)] at hθ
      repeat rw [eq_div_iff_mul_eq (by positivity)] at hφ
      -- Rewrite h
      rw [← hθ.1] at h
      nth_rw 2 [← hθ.2] at h 
      rw [← hφ.1] at h
      nth_rw 2 [← hφ.2] at h
      conv at h =>
        intro x
        lhs
        equals 1 - √(a ^ 2 + b ^2) * cos (x - θ) - √(A ^ 2 + B ^ 2) * cos (2 * x - φ) =>
          rw [cos_sub, cos_sub]
          linarith
      constructor
      · -- Prove a ^ 2 + b ^ 2 ≤ 2
        -- Substitute x + π / 2 into h
        have h' : ∀ x, 1 + √(a ^ 2 + b ^ 2) * sin (x - θ) + √(A ^ 2 + B ^ 2) * cos (2 * x - φ) ≥ 0 := by
          intro x
          specialize h (x + π / 2)
          rw [add_comm x, add_sub_assoc, add_comm (π / 2), cos_add_pi_div_two, mul_add, mul_div_cancel₀ π (by linarith), add_sub_assoc, add_comm π, cos_add_pi, mul_neg, sub_neg_eq_add, mul_neg, sub_neg_eq_add] at h
          tauto
        -- Add h and h' together
        have key : ∀ x, 2 + √(a ^ 2 + b ^ 2) * (sin (x - θ) - cos (x - θ)) ≥ 0 := by
          intro x
          linear_combination (h x) + (h' x)
        -- Bound sin to get desired result
        conv at key =>
          intro x
          rw [l_sin_sub_cos]
        specialize key (θ - π / 4)
        rw [show θ - π / 4 - θ - π / 4 = - (π / 2) by linarith, sin_neg, sin_pi_div_two, mul_neg, mul_neg, ← sub_eq_add_neg, mul_one, ← sqrt_mul (by positivity), ge_iff_le, sub_nonneg, ← sq_le_sq₀ (by positivity) (by positivity), sq_sqrt (by positivity)] at key
        linarith
      · -- Prove A ^ 2 + B ^ 2 ≤ 1
        -- Substitute x + π into h
        have h' : ∀ x, 1 + √(a ^ 2 + b ^ 2) * cos (x - θ) - √(A ^ 2 + B ^ 2) * cos (2 * x - φ) ≥ 0 := by
          intro x
          specialize h (x + π)
          rw [add_comm x, add_sub_assoc, add_comm π, cos_add_pi, mul_neg, sub_neg_eq_add, mul_add, add_sub_assoc (2 * π), add_comm (2 * π), cos_add_two_pi] at h
          tauto
        -- Add h and h' together
        have key : ∀ x, 2 - 2 * √(A ^ 2 + B ^ 2) * cos (2 * x - φ) ≥ 0 := by
          intro x
          linear_combination (h x) + (h' x)
        -- Substitute φ / 2 into x to get the desired result
        specialize key (φ / 2)
        rw [mul_div_cancel₀ φ (by positivity), sub_self, cos_zero, mul_one, ge_iff_le, sub_nonneg, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, sq_sqrt (by positivity)] at key
        linarith
