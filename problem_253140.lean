import Mathlib

open Finset Nat

/- 1.81 Proof: The sum of squares of 1984 consecutive positive integers is not a perfect square of an integer. -/

theorem number_theory_253140 : ¬ ∃ n, ∃ m, m > 0 ∧ n^2 = ∑ i ∈ Finset.range 1984, (m + i)^2 := by
  -- Evaluate the sum of 1984 consecutive integers
  have sum_lin (m : ℕ) : ∑ i ∈ range 1984, (m + i) = 1984*m + 1983 * 1984 / 2 := by
    -- Use induction
    induction m with
    | zero => norm_num
    | succ m ih =>
      have reorder : ∀ i ∈ range 1984, m + 1 + i = (m + i) + 1 := by intro i hi; ring
      rw [sum_congr (by rfl) reorder, sum_add_distrib, ih]
      ring
  -- Evaluate the sum of 1984 consecutive squares
  have sum_squares (m : ℕ) : ∑ i ∈ range 1984, (m + i)^2 = 32 * (62 * m * (m + 1983) + 31 * 661 * 3967) := by
    -- Use induction
    induction m with
    | zero => norm_num
    | succ m ih =>
      -- Expand the squares and use sum_lin
      have expand_sq : ∀ i ∈ range 1984, (m + 1 + i)^2 = (m + i)^2 + 2*(m + i) + 1 := by intro i hi; ring
      rw [sum_congr (by rfl) expand_sq, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_lin, ih]
      ring
  -- Use proof by contradiction
  by_contra h
  rcases h with ⟨n, m, m_pos, h⟩
  rw [sum_squares] at h
  -- Squares have an even number of twos
  have exp_even_sq : Nat.factorization (n^2) 2 % 2 = 0 := by
    rw [factorization_pow]
    simp
  -- Our big expression is odd
  have exp_odd : ¬ 2 ∣ 62 * m * (m + 1983) + 31 * 661 * 3967 := by
    apply Odd.not_two_dvd_nat
    use 31 * m * (m + 1983) + 40643898
    ring
  -- The RHS has an odd number of twos
  have exp_odd_rhs : Nat.factorization (32 * (62 * m * (m + 1983) + 31 * 661 * 3967)) 2 % 2 = 1 := by
    simp
    rw [factorization_eq_zero_of_not_dvd exp_odd]
    rw [(show 32 = 2^5 by norm_num), factorization_pow]
    simp
    norm_num
  rw [h] at exp_even_sq
  -- Obtain a contradiction
  rw [exp_odd_rhs] at exp_even_sq
  norm_num at exp_even_sq
