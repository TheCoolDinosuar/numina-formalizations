import Mathlib

open Real Set
open scoped Real

/- For which values of the parameter $p$ does the inequality


$$

\left(1+\frac{1}{\sin x}\right)^{3} \geq \frac{p}{\tan^{2} x}

$$


hold for any $0<x<\frac{\pi}{2}$? -/
theorem inequalities_211515 (p : ℝ) :
    (∀ x : ℝ, 0 < x ∧ x < π / 2 → (1 + 1 / sin x) ^ 3 ≥ p / tan x ^ 2) ↔ p ≤ 8 := by
  conv_lhs =>
    intro x hx
    rw [tan_eq_sin_div_cos, div_pow, ← div_mul, cos_sq']
    -- Translate in terms of y
  trans ∀ y : ℝ, 0 < y ∧ y < 1 → (1 + 1 / y) ^ 3 ≥ p / y ^ 2 * (1 - y ^ 2)
  · constructor
    · rintro h y ⟨hy₀, hy₁⟩
      -- Reverse trig sub
      let x := arcsin y
      -- Prove necessary bounds on x
      have hx₀ : 0 < x := by aesop
      have hx₁ : x < π / 2 := by aesop
      have hx : y = sin x := by rw [sin_arcsin (by linarith) (by linarith)]
      rw [hx]
      exact h x ⟨hx₀, hx₁⟩
    · rintro h x ⟨hx₀, hx₁⟩
      -- Trig sub
      let y := sin x
      -- Prove necessary bounds on y
      have hy₀ : 0 < y := by unfold y; exact sin_pos_of_pos_of_lt_pi hx₀ (by linarith)
      have hy₁ : y < 1 := by unfold y; refine arcsin_lt_pi_div_two.mp ?_; rw [arcsin_sin (by linarith) (by linarith)]; tauto
      change (1 + 1 / y) ^ 3 ≥ p / y ^ 2 * (1 - y ^ 2)
      exact h y ⟨hy₀, hy₁⟩
  constructor
  · -- Prove that p ≤ 8 is necessary
    intro h
    -- We do this by showing that y = 1/3 violates the inequality when 8 < p
    by_contra! hp
    specialize h (1/3)
    norm_num at h
    linarith
  · -- Prove that p ≤ 8 is sufficient
    rintro hp y ⟨hy₀, hy₁⟩
    have : p < 0 ∨ 0 ≤ p := lt_or_le p 0
    cases this with
    | inl h => 
      trans 0
      · positivity
      · rw [ge_iff_le, mul_nonpos_iff]
        right
        constructor
        · rw [div_nonpos_iff]
          right
          exact ⟨by linarith, by nlinarith⟩
        · nlinarith
    | inr h =>
      -- Multiply by y ^ 3 on both sides
      rw [ge_iff_le, ← mul_le_mul_left (show 0 < y ^ 3 by positivity)]
      -- Simplify
      suffices p * y * (1 - y) * (1 + y) ≤ (1 + y) ^ 3 by
        rw [← mul_assoc, ← mul_div_assoc, mul_comm (y ^ 3) p, mul_div_assoc, ← mul_pow, mul_add]
        nth_rw 1 [show (1 : ℝ) = 1 ^ 2 by simp] 
        rw [sq_sub_sq, mul_one, ← mul_div_assoc y 1 y, mul_one, div_self (by positivity), pow_succ, mul_comm (y ^ 2) y, mul_div_assoc, div_self (by positivity)]
        linarith
      -- Cancel a (1 + y) factor on each side
      rw [pow_succ, mul_le_mul_right (by positivity)]
      -- Rewrite as a quadratic
      suffices (1 + p) * y ^ 2 + (2 - p) * y + 1 ≥ 0 by linarith
      have : p ≤ 2 ∨ 2 < p := le_or_lt p 2
      cases this with
      | inl h =>
        have : (1 + p) * y ^ 2 ≥ 0 := by positivity
        have : (2 - p) * y ≥ 0 := by apply mul_nonneg <;> linarith
        linarith
      | inr h =>
        -- Complete the square
        conv_lhs =>
          equals (1 + p) * (y ^ 2 + (2 - p) / (1 + p) * y + 1 / (1 + p)) =>
            rw [mul_add, mul_add, mul_div, mul_one, div_self (by linarith), ← mul_assoc, ← mul_div_assoc, mul_comm (1 + p) (2 - p), mul_div_assoc, div_self (by positivity), mul_one]
        -- Long simplification
        conv_lhs => 
          rhs
          equals (y + (2 - p) / (2 + 2 * p)) ^ 2 + 1 / (1 + p) - ((2 - p) / (2 + 2 * p)) ^ 2 =>
            rw [add_sq]
            conv_rhs =>
              lhs
              lhs
              lhs
              rhs
              equals (2 - p) / (1 + p) * y =>
                rw [show 2 + 2 * p = 2 * (1 + p) by linarith]
                rw [mul_assoc, mul_comm y, ← mul_assoc, mul_left_inj' (by positivity), ← div_div, ← mul_div_assoc, div_left_inj' (by positivity), mul_div_cancel₀ (2 - p) (by positivity)] 
            linarith
        apply mul_nonneg (by positivity)
        calc
          0 ≤ (p * (8 - p)) / (2 + 2 * p) ^ 2 := by apply div_nonneg (by nlinarith) (by positivity)
          _ = (4 + 4 * p) / (2 + 2 * p) ^ 2 - (4 - 4 * p + p ^ 2) / (2 + 2 * p) ^ 2 := by rw [div_sub_div_same, div_left_inj' (by positivity)]; linarith
          _ = 1 / (1 + p) - (4 - 4 * p + p ^ 2) / (2 + 2 * p) ^ 2 := by rw [sub_left_inj, show 4 + 4 * p = 4 * (1 + p) by linarith, show 2 + 2 * p = 2 * (1 + p) by linarith, mul_comm 2, mul_pow, ← div_div, pow_two, ← div_div, mul_div_assoc, div_self (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num, mul_one, div_div, mul_comm, ← div_div, div_self (by positivity)]
          _ = 1 / (1 + p) - (2 - p) ^ 2 / (2 + 2 * p) ^ 2 := by congr; linarith
          _ ≤ _ := by rw [← zero_add (1 / _ - _), add_sub_assoc]; gcongr; positivity; rw [div_pow]
