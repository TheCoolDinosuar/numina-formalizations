import Mathlib

open Nat Prime

/- Let $P$ be the product of the first $100$ [ positive](https://artofproblemsolving.com/wiki/index.php/Positive_integer) [odd integers](https://artofproblemsolving.com/wiki/index.php/Odd_integer). Find the largest integer $k$ such that $P$ is divisible by $3^k .$ -/
theorem number_theory_93253 :
  IsGreatest {k | 0 < k ∧ (3 ^ k : ℕ) ∣ ∏ i ∈ Finset.range 100, (2 * i + 1)} 49 := by 
  have factor_3 : (∏ i ∈ Finset.range 100, (2 * i + 1)).factorization 3 = 49 := by
    repeat rw [Finset.range_succ, Finset.prod_insert (by simp)]
    have factor_199 : kj
  have product_pos : (∏ i ∈ Finset.range 100, (2 * i + 1)) ≠ 0 := by positivity
  constructor
  · constructor
    · positivity
    have product_pos : (∏ i ∈ Finset.range 100, (2 * i + 1)) ≠ 0 := by positivity
    rw [← factor_3, pow_dvd_iff_le_factorization prime_three product_pos]
  rw [upperBounds]
  dsimp
  rintro a ⟨pos_a, ha⟩
  rw [← factor_3, ← pow_dvd_iff_le_factorization prime_three product_pos]
  exact ha
