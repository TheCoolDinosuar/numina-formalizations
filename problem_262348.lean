import Mathlib

open Complex ComplexConjugate

-- If z lies on the unit circle, it is nonzero
lemma l_ne_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z ≠ 0 := by
  by_contra h
  rw [h, norm_zero] at hz
  linarith

-- If ‖z‖ = 1, then conj z = 1 / z
lemma l_conj_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    conj z = 1 / z := by
  -- The product of z and its conjugate is 1
  have : z * conj z = 1 := by
    rw [show (1 : ℂ) = normSq z by rw [normSq_eq_norm_sq, hz]; simp, mul_comm]
    symm
    -- Use the fact that z * conj z = ‖z‖ ^ 2
    apply normSq_eq_conj_mul_self
  -- Multiply by z on both sides
  rw [← mul_left_inj' (show z ≠ 0 by exact l_ne_zero_of_norm_eq_one hz)]
  rw [mul_comm, this, div_mul_cancel₀ 1 (l_ne_zero_of_norm_eq_one hz)]

-- Given complex numbers z i that satisfy the condition of the question, we can clear the denominators
lemma l_key {z : Fin 3 → ℂ} (hz : ∀ i, z i ≠ 0) 
    (h : z 0 / z 1 + z 1 / z 2 + z 2 / z 0 = 1) :
    z 0 ^ 2 * z 2 + z 1 ^ 2 * z 0 + z 2 ^ 2 * z 1 = z 0 * z 1 * z 2 := by
  conv at h =>
    -- Clear denominators
    rw [← mul_left_inj' (show z 0 * z 1 * z 2 ≠ 0 by repeat apply mul_ne_zero; repeat tauto)]
    rw [add_mul, add_mul, one_mul]
    repeat rw [mul_comm (_ / _), ← mul_div_assoc]
    lhs
    equals z 0 ^ 2 * z 2 * (z 1 / z 1) + z 1 ^ 2 * z 0 * (z 2 / z 2) + z 2 ^ 2 * z 1 * (z 0 / z 0) => ring
  repeat rw [div_self (by tauto), mul_one] at h
  tauto

/- Example 4 Given real numbers $a, b, c$. It is known that complex numbers $z_{1}, z_{2}, z_{3}$ satisfy:

$$

\left\{\begin{array}{l}
\left|z_{1}\right|=\left|z_{2}\right|=\left|z_{3}\right|=1, \\
\frac{z_{1}}{z_{2}}+\frac{z_{2}}{z_{3}}+\frac{z_{3}}{z_{1}}=1 .
\end{array}\right.

$$


Find $|a z_{1}+b z_{2}+c z_{3}|$. -/
theorem algebra_262348 (a b c : ℝ) (z : Fin 3 → ℂ)
    (h₁ : ∀ i, ‖z i‖ = 1)
    (h₂ : z 0 / z 1 + z 1 / z 2 + z 2 / z 0 = 1) :
    ‖a * z 0 + b * z 1 + c * z 2‖ = Real.sqrt ((a + b) ^ 2 + c ^ 2) 
    ∨ ‖a * z 0 + b * z 1 + c * z 2‖ = Real.sqrt ((b + c) ^ 2 + a ^ 2)
    ∨ ‖a * z 0 + b * z 1 + c * z 2‖ = Real.sqrt ((c + a) ^ 2 + b ^ 2) := by
  -- Show z i is nonzero
  have hz : ∀ i, z i ≠ 0 := by
    intro i
    specialize h₁ i
    -- Use contradiction
    by_contra h
    -- If z i was zero, then its norm is 0, not 1
    rw [h, norm_zero] at h₁
    linarith
  -- Two of z 0, z 1, and z 2 are equal to each other
  have z_cases : z 0 = z 1 ∨ z 1 = z 2 ∨ z 2 = z 0 := by
    have h₃ : z 0 ^ 2 * z 2 + z 1 ^ 2 * z 0 + z 2 ^ 2 * z 1 = z 0 * z 1 * z 2 := l_key hz
    -- Apply the complex conjugate of both sides of h₂
    apply_fun conj at h₂
    -- Simplify to get a similar form as the original h₂
    simp at h₂
    repeat 
      rw [l_conj_of_norm_eq_one (h₁ _), ← div_mul, div_one] at h₂
    repeat
      rw [mul_comm (_ / _), ← mul_div_assoc, mul_one] at h₂
    -- Define z' as a permutation of z
    let z' := ![z 1, z 0, z 2]
    -- z' satisfies the same nonzero condition
    have hz' : ∀ i, z' i ≠ 0 := by 
      intro i
      fin_cases i <;> 
      { unfold z'
        simp
        tauto }
    rw [add_assoc, add_comm _ (_ / _), ← add_assoc] at h₂ 
    -- By the key lemma, we get a result 
    have h₄ : z' 0 ^ 2 * z' 2 + z' 1 ^ 2 * z' 0 + z' 2 ^ 2 * z' 1 = z' 0 * z' 1 * z' 2 := l_key hz' h₂
    unfold z' at h₄
    simp at h₄
    -- By combining h₄ and h₅ and factoring, we can deduce our claim
    have h₅ : (z 0 - z 1) * (z 1 - z 2) * (z 2 - z 0) = 0 := by
      rw [mul_comm (z 1)] at h₄
      rw [← h₄] at h₃
      simp only [sub_mul, mul_sub, ← sub_add, add_mul, ← sub_add, ← sub_sub]
      rw [← sub_eq_zero] at h₃
      repeat rw [pow_two] at h₃



  -- Casework on which is which
  rcases z_cases with h | h | h
  · sorry
  · sorry
  · sorry
