import Mathlib

open Real Set
open scoped BigOperators

/- 3. Let $a_{i} \geqslant 0, x_{i} \in \mathbf{R}(i=1,2, \cdots, n)$. Prove:

$$

\begin{array}{l}
\left(\left(1-\sum_{i=1}^{n} a_{i} \cos x_{i}\right)^{2}+\left(1-\sum_{i=1}^{n} a_{i} \sin x_{i}\right)^{2}\right)^{2} \\
\geqslant 4\left(1-\sum_{i=1}^{n} a_{i}\right)^{3}
\end{array}

$$
 -/
theorem inequalities_209962 {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (x : Fin n → ℝ) :
    ((1 - ∑ i, a i * cos (x i))^2 + (1 - ∑ i, a i * sin (x i))^2)^2 ≥
    4 * (1 - ∑ i, a i)^3 := by
  -- The LHS is either positive or negative
  have : 1 - ∑ i, a i ≤ 0 ∨ 1 - ∑ i, a i ≥ 0 := LinearOrder.le_total (1 - ∑ i : Fin n, a i) 0
  rcases this with h | h
  · -- If the LHS is negative, just use the trivial inequality
    trans 0
    · apply sq_nonneg
    rw [ge_iff_le]
    -- Show the LHS is negative
    rw [mul_nonpos_iff]
    left
    refine ⟨by nlinarith, ?_⟩
    apply Odd.pow_nonpos
    · use 1; norm_num
    assumption
  have : (1 - ∑ i, a i * sin x i) ^ 2 ≥ (1 - ∑ i, a i) * (1 - ∑ i, a i * sin (x i ^ 2))
