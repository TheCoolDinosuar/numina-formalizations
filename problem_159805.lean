import Mathlib

open Real Set
open scoped BigOperators

-- If x has a magnitude at most 1, we can do a trig sub
lemma l_trig_sub (x : ℝ) (h : |x| ≤ 1) : ∃ θ, sin θ = x := by
  rw [abs_le] at h
  -- Use the arcsin function
  use arcsin x
  rw [sin_arcsin (by linarith) (by linarith)]

-- |x| is either +x or -x, a weakening of abs_cases.
lemma l_abs_pos_or_neg (x : ℝ) : |x| = x ∨ |x| = -x := by
  have case : _ := abs_cases x
  rcases case with ⟨h, h'⟩ | ⟨h, h'⟩
  · -- Positive case
    left
    tauto
  -- Negative case
  right 
  tauto

-- Show that the set of all values obtained by the expression is just the interval Icc (-1) 1
lemma l_key : {y : ℝ | ∃ x1 x2 : ℝ, y = x1 * x2 - sqrt ((1 - x1 ^ 2) * (1 - x2 ^ 2)) ∧
      |x1| ≤ 1 ∧ |x2| ≤ 1} = Icc (-1) 1 := by
  -- Use extensionality
  ext r
  simp
  constructor
  · -- Show that if a value is obtained, it lies in [-1, 1]
    intro h
    rcases h with ⟨a, b, ⟨h, ha, hb⟩⟩
    -- Do the trig sub for a and b
    rcases l_trig_sub a ha with ⟨α, hα⟩
    rcases l_trig_sub b hb with ⟨β, hβ⟩
    rcases l_abs_pos_or_neg (cos α * cos β) with h' | h'
    · -- cos α * cos β is positive
      conv at h =>
        rw [← hα, ← hβ]
        rw [← cos_sq', ← cos_sq']
        rw [← mul_pow, sqrt_sq_eq_abs]
      rw [h', ← neg_sub, ← cos_add] at h
      rw [← abs_le, h, abs_neg]
      apply abs_cos_le_one
    -- cos α * cos β is positive
    conv at h =>
      rw [← hα, ← hβ]
      rw [← cos_sq', ← cos_sq']
      rw [← mul_pow, sqrt_sq_eq_abs]
    rw [h', sub_neg_eq_add, add_comm, ← cos_sub] at h
    rw [← abs_le, h]
    apply abs_cos_le_one
  -- If a value lies in [-1, 1], it is obtained
  intro hr
  rw [← abs_le] at hr
  -- Explicit easy construction
  use 1
  use r
  simp
  tauto

lemma l_key' : {y : ℝ | ∃ x1 x2 : ℝ, y = x1 * x2 + sqrt ((1 - x1 ^ 2) * (1 - x2 ^ 2)) ∧
      |x1| ≤ 1 ∧ |x2| ≤ 1} = Icc (-1) 1 := by
  -- Use extensionality
  ext r
  simp
  constructor
  · -- Show that if a value is obtained, it lies in [-1, 1]
    intro h
    rcases h with ⟨a, b, ⟨h, ha, hb⟩⟩
    -- Do the trig sub for a and b
    rcases l_trig_sub a ha with ⟨α, hα⟩
    rcases l_trig_sub b hb with ⟨β, hβ⟩
    rcases l_abs_pos_or_neg (cos α * cos β) with h' | h'
    · -- cos α * cos β is positive
      conv at h =>
        rw [← hα, ← hβ]
        rw [← cos_sq', ← cos_sq']
        rw [← mul_pow, sqrt_sq_eq_abs]
      rw [h', add_comm, ← cos_sub] at h
      rw [← abs_le, h]
      apply abs_cos_le_one
    -- cos α * cos β is positive
    conv at h =>
      rw [← hα, ← hβ]
      rw [← cos_sq', ← cos_sq']
      rw [← mul_pow, sqrt_sq_eq_abs]
    rw [h', ← sub_eq_add_neg, ← neg_sub, ← cos_add] at h
    rw [← abs_le, h, abs_neg]
    apply abs_cos_le_one
  -- If a value lies in [-1, 1], it is obtained
  intro hr
  rw [← abs_le] at hr
  -- Explicit easy construction
  use 1
  use r
  simp
  tauto

/- Task 9/83 Determine the maximum and minimum of the functions


$$

y=x_{1} x_{2} \pm \sqrt{\left(1-x_{1}\right)^{2}\left(1-x_{2}\right)^{2}}

$$


for $\left|x_{1}\right| \leq 1,\left|x_{2}\right| \leq 1$, without using tools of differential calculus! -/
theorem algebra_159805 :
    IsGreatest {y : ℝ | ∃ x1 x2 : ℝ, y = x1 * x2 + sqrt ((1 - x1 ^ 2) * (1 - x2 ^ 2)) ∧
      |x1| ≤ 1 ∧ |x2| ≤ 1} 1 ∧
    IsGreatest {y : ℝ | ∃ x1 x2 : ℝ, y = x1 * x2 - sqrt ((1 - x1 ^ 2) * (1 - x2 ^ 2)) ∧
      |x1| ≤ 1 ∧ |x2| ≤ 1} 1 ∧
    IsLeast {y : ℝ | ∃ x1 x2 : ℝ, y = x1 * x2 + sqrt ((1 - x1 ^ 2) * (1 - x2 ^ 2)) ∧
      |x1| ≤ 1 ∧ |x2| ≤ 1} (-1) ∧
    IsLeast {y : ℝ | ∃ x1 x2 : ℝ, y = x1 * x2 - sqrt ((1 - x1 ^ 2) * (1 - x2 ^ 2)) ∧
      |x1| ≤ 1 ∧ |x2| ≤ 1} (-1) := by
  -- Use the key lemmas to rewrite
  rw [l_key, l_key']
  -- The rest is trivial by definition
  unfold IsGreatest IsLeast upperBounds lowerBounds
  simp
  rintro x hx hy
  linarith
