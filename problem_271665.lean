import Mathlib

open Real Set
open scoped Real

/- 1. (YUG) Find all real numbers $x \in[0,2 \pi]$ such that

$$

2 \cos x \leq|\sqrt{1+\sin 2 x}-\sqrt{1-\sin 2 x}| \leq \sqrt{2} \text {. }

$$
 -/
theorem inequalities_271665 (x : ℝ) (hx : x ∈ Icc 0 (2 * π)) :
    2 * cos x ≤ |sqrt (1 + sin (2 * x)) - sqrt (1 - sin (2 * x))| ∧
    |sqrt (1 + sin (2 * x)) - sqrt (1 - sin (2 * x))| ≤ sqrt 2 ↔
    π / 4 ≤ x ∧ x ≤ 7 * π / 4 := by
  -- Here are some lemmas we will need 
  -- Fill in the sorry by showing that if x is between 0 and 2π, then cos x is ≤ 0 iff x ∈ [π/2, 3π/2]
  have cos_nonpos_iff : cos x ≤ 0 ↔ π / 2 ≤ x ∧ x ≤ 3 * π / 2 := by sorry
  -- Fill in the sorry by showing that if x is between 0 and 2π, then cos (2x) is ≤ 0 iff x ∈ [π/4, 3π/4] ∪ [5π/4, 7π/4]
  have cos_mul_two_nonpos_iff : cos (x * 2) ≤ 0 ↔ (π / 4 ≤ x ∧ x ≤ 3 * π / 4 ∨ 5 * π / 4 ≤ x ∧ x ≤ 7 * π / 4) := by sorry
  -- Fill in the sorry by showing that if x is between 0 and 2π, then cos x is ≥ 0 iff x ∈ [0, π/2] ∪ [3π/2, 2π]
  have cos_pos_iff : 0 ≤ cos x ↔ 0 ≤ x ∧ x ≤ π / 2 ∨ 3 * π / 2 ≤ x ∧ x ≤ 2 * π := by sorry
  -- Let S be the middle expression
  let S := |sqrt (1 + sin (2 * x)) - sqrt (1 - sin (2 * x))|
  -- Simplify S^2
  have s_sq : S^2 = 2 - 2 * |cos (2 * x)| := by
    have rad_pos : 0 ≤ 1 + sin (2 * x) := by linarith [neg_one_le_sin (2 * x)]
    have rad_pos' : 0 ≤ 1 - sin (2 * x) := by linarith [sin_le_one (2 * x)]
    -- Direct expansion
    rw [pow_two, abs_sub_sq, ← sqrt_mul rad_pos, sqrt_mul_self rad_pos, ← sqrt_mul rad_pos', sqrt_mul_self rad_pos', mul_assoc, ← sqrt_mul rad_pos, ← sq_sub_sq]
    simp
    norm_num
    -- Use Pythagorean identity
    rw [← cos_sq', sqrt_sq_eq_abs]
  -- Show that the right inequality is always true
  have s_le_sqrt_two : S ≤ √2 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    -- Use the value of S^2 to conclude
    simp [s_sq]
  -- Only need to look at lower bound
  rw [and_iff_left s_le_sqrt_two]
  have cos_cases : cos x ≤ 0 ∨ 0 ≤ cos x := LinearOrder.le_total (cos x) 0
  rcases cos_cases with cos_neg | cos_pos
  · -- If cos x ≤ 0, the inequality is always true
    have x_ineq : π / 2 ≤ x ∧ x ≤ 3 * π / 2 := cos_nonpos_iff.mp cos_neg
    constructor
    · intro _
      exact ⟨by linarith, by linarith⟩
    intro _
    trans 0
    · linarith
    exact abs_nonneg _
  -- Helper lemma
  have le_neg_abs_self_of_nonpos (x : ℝ) : x ≤ - |x| ↔ x ≤ 0 := by
    constructor
    · intro h
      contrapose! h
      trans 0
      rw [abs_of_pos h] 
      repeat linarith
    intro hx
    rw [abs_of_nonpos hx]
    linarith
  -- Rewrite the inequality
  conv =>
    lhs
    rw [← sq_le_sq₀ (by linarith) (abs_nonneg _)]
    -- Use S^2 expression
    simp [s_sq, mul_pow, cos_sq]
    ring
    rw [sub_eq_add_neg, add_le_add_iff_left 2, ← neg_mul, mul_le_mul_right (by positivity), le_neg_abs_self_of_nonpos]
  constructor
  · -- Show the forward direction
    intro h
    have x_ineq : π / 4 ≤ x ∧ x ≤ π / 2 ∨ 3 * π / 2 ≤ x ∧ x ≤ 7 * π / 4 := by
      -- Derive bounds from lemmas
      have pos_cond : _ := cos_pos_iff.mp cos_pos
      have neg_cond : _ := cos_mul_two_nonpos_iff.mp h
      -- Casework on which part of the unit circle x lies in
      -- A lot of fiddling with inequalities
      rcases pos_cond with c1 | c2
      · left
        rcases neg_cond with c1' | c2'
        · exact ⟨by linarith, by linarith⟩
        exact ⟨by linarith, by linarith⟩
      right
      rcases neg_cond with c1' | c2'
      · exact ⟨by linarith, by linarith⟩
      exact ⟨by linarith, by linarith⟩
    rcases x_ineq with hx | hx
    -- Split the domain of x into two parts
    · exact ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩
  -- Prove the opposite direction using the lemmas
  intro hx
  have pos_cond : _ := cos_pos_iff.mp cos_pos
  rw [cos_mul_two_nonpos_iff]
  rcases pos_cond with c1 | c2
  · left
    exact ⟨by linarith, by linarith⟩
  right
  exact ⟨by linarith, by linarith⟩
