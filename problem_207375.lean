import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

open Finset Real

/- 3. Let $x=\sqrt{1+\frac{1}{1^{2}}+\frac{1}{2^{2}}}+\sqrt{1+\frac{1}{2^{2}}+\frac{1}{3^{2}}}+\cdots+\sqrt{1+\frac{1}{2012^{2}}+\frac{1}{2013^{2}}}$. Find the value of $x-[x]$, where $[x]$ denotes the greatest integer not exceeding $x$.
(1 mark)
設 $x=\sqrt{1+\frac{1}{1^{2}}+\frac{1}{2^{2}}}+\sqrt{1+\frac{1}{2^{2}}+\frac{1}{3^{2}}}+\cdots+\sqrt{1+\frac{1}{2012^{2}}+\frac{1}{2013^{2}}}$ 。求 $x-[x]$ 的值 （這裡 $[x]$ 表示不超過 $x$ 的最大整數）。 -/
theorem algebra_207375 :
    (∑ i ∈ Finset.range 2012, sqrt (1 + 1 / (i + 1)^2 + 1 / (i + 2)^2)) - ⌊∑ i ∈ Finset.range 2012, sqrt (1 + 1 / (i + 1)^2 + 1 / (i + 2)^2)⌋ = 2012 / 2013 := by
  -- Simplify the square roots
  have identity : ∀ x ∈ Finset.range 2012, sqrt (1 + 1 / (x + 1)^2 + 1 / (x + 2)^2) = 1 + 1 / ((x + 1) * (x + 2)) := by
    intro x hx
    rw [sqrt_eq_cases]
    left
    constructor
    · -- It's just expanding everything and doing a computation
      field_simp
      ring
    -- Check that radicand is positive
    positivity
  -- Rewrite the resulting expression so that we can telescope
  have telescope : ∀ x ∈ Finset.range 2012, 1 / ((x + 1 : ℝ) * (x + 2)) = 1 / (x + 1) - 1 / (x + 2) := by
    intro x hx
    -- Simple Algebra
    field_simp
    norm_num
  rw [sum_congr rfl identity, sum_add_distrib, sum_congr rfl telescope]
  -- Simplify what's left
  norm_num
  let f := fun (n : ℕ) => (n + 1 : ℝ)⁻¹
  have f_rw : ∀ x ∈ Finset.range 2012, (x + 1 : ℝ)⁻¹ = f x := by simp
  have f_rw' : ∀ x ∈ Finset.range 2012, (x + 2 : ℝ)⁻¹ = f (x + 1) := by intro x hx; unfold f; push_cast; rw [add_assoc]; norm_num
  -- Use telescoping series
  rw [sum_congr rfl f_rw, sum_congr rfl f_rw', ← sum_sub_distrib, sum_range_sub']
  -- A trivial computation
  norm_num
