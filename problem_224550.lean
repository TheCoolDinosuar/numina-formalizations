import Mathlib

open Real Finset

/- 8.9. Prove the inequality


$$

\left(\sum_{i=1}^{k} a_{i} b_{i}\right)^{2} \leqslant\left(\sum_{i=1}^{k} a_{i}^{2}\right)\left(\sum_{i=1}^{k} b_{i}^{2}\right)

$$


The inequality in problem 8.9 is called the Cauchy inequality. Other proofs of it are given in problems 1.9 and 5.12. -/
theorem inequalities_224550 (a b : ℕ → ℝ) : (∑ i < k, a i * b i) ^ 2 ≤ (∑ i < k, (a i) ^ 2) * (∑ i < k, (b i) ^ 2) := by
  -- Define A and B
  let A := sqrt (∑ i < k, (a i)^2)
  let B := sqrt (∑ i < k, (b i)^2)
  -- Evaluate expression for A^2
  have A_sq : A^2 = ∑ i < k, (a i)^2 := by
    apply sq_sqrt
    rw [show (0 : ℝ) = ∑ i < k, 0 by simp]
    apply sum_le_sum
    intro i hi
    nlinarith
  -- Evaluate expression for B^2
  have B_sq : B^2 = ∑ i < k, (b i)^2 := by
    apply sq_sqrt
    rw [show (0 : ℝ) = ∑ i < k, 0 by simp]
    apply sum_le_sum
    intro i hi
    nlinarith
  -- Do casework on whether A or B are equal to 0. In our case, when either is 0, the problem is easy.
  have A_nonzero : A = 0 ∨ NeZero A := eq_zero_or_neZero A
  have B_nonzero : B = 0 ∨ NeZero B := eq_zero_or_neZero B
  -- Case if A is 0 or nonzero
  rcases A_nonzero with zero | A_nonzero
  -- Show that every a_i is 0 if A is zero by trivial inequality.
  · have a_zero : ∀ i < k, a i = 0 := by
      intro i hi
      have : (a i)^2 = 0 := by
        have : (a i)^2 ≥ 0 := by nlinarith
        have : (a i)^2 ≤ 0 := by
          calc
            (a i)^2 ≤ ∑ n < k, (a n)^2 := by sorry
            _ = A^2 := symm A_sq
            _ = 0 := by rw [zero]; simp
        linarith
      nlinarith
    calc
      (∑ i < k, a i * b i)^2 = 0 := by sorry
      _ = (∑ i < k, a i ^ 2) * (∑ i < k, b i ^ 2) := by rw [← A_sq, ← B_sq, zero]; simp
    rfl
  -- Case if B is 0 or nonzero
  rcases B_nonzero with zero | B_nonzero
  · have b_zero : ∀ i < k, b i = 0 := by
      intro i hi
      have : (b i)^2 = 0 := by
        have : (b i)^2 ≥ 0 := by nlinarith
        have : (b i)^2 ≤ 0 := by
          calc
            (b i)^2 ≤ ∑ n < k, (b n)^2 := by sorry
            _ = B^2 := symm B_sq
            _ = 0 := by rw [zero]; simp
        linarith
      nlinarith
    calc
      (∑ i < k, a i * b i)^2 = 0 := by sorry
      _ = (∑ i < k, a i ^ 2) * (∑ i < k, b i ^ 2) := by rw [← A_sq, ← B_sq, zero]; simp
    rfl
  -- Now we know that A and B are both nonzero
  -- Result of the GM-QM inequality
  have gmqm (x y : ℝ) : x*y ≤ (x^2 + y^2) / 2 := by
    calc
      x*y ≤ x*y + 1/2 * (x^2 - 2*x*y + y^2) := by nlinarith [(show x^2 - 2*x*y + y^2 = (x - y)^2 by ring)]
      _ = (x^2 + y^2) / 2 := by ring
  have gmqm' : ∀ i ∈ Iio k, (a i / A) * (b i / B) ≤ ((a i / A)^2 + (b i / B)^2) / 2 := (fun i _ => gmqm (a i / A) (b i / B))
  -- Use gmqm to bound a sum
  have bound : ∑ i < k, (a i / A) * (b i / B) ≤ 1 := by
    calc
      ∑ i < k, (a i / A) * (b i / B) ≤ ∑ i < k, ((a i / A)^2 + (b i / B)^2) / 2 := sum_le_sum gmqm'
      _ = 1 / (2*A^2) * ∑ i < k, (a i)^2 + 1 / (2*B^2) * ∑ i < k, (b i)^2 := by
        simp [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro x hx
        ring
      -- Substitute in A^2 and B^2
      _ = 1 / (2*A^2) * A^2 + 1 / (2*B^2) * B^2 := by rw [← sq_sqrt (show 0 ≤ ∑ i < k, (a i)^2 by positivity), ← sq_sqrt (show 0 ≤ ∑ i < k, (b i)^2 by positivity)]
      _ = 1 / 2 * (1 / A^2 * A^2) + 1 / 2 * (1 / B^2 * B^2) := by ring
      _ = 1 / 2 + 1 / 2 := by 
        repeat rw [div_mul_cancel₀ 1]
        · simp
        · intro hB
          rw [sq_eq_zero_iff] at hB
          exact B_nonzero.out hB
        intro hA
        rw [sq_eq_zero_iff] at hA
        exact A_nonzero.out hA
      _ = 1 := by norm_num
  -- Now use the bound to derive the inequality.
  calc
    (∑ i < k, a i * b i)^2 = A^2 * B^2 * (∑ i < k, (a i / A) * (b i / B))^2 := by sorry
    _ ≤ A^2 * B^2 := by sorry
  rw [A_sq, B_sq]
