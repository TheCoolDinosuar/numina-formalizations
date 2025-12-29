import Mathlib

open Real

-- a + 1/a = 2 iff a = 1.
lemma l_add_one_div_self_eq_two {a : ℝ} : a + 1/a = 2 ↔ a = 1 := by
  constructor
  · -- Show forward direction
    intro ha
    -- a is nonzero
    have : a ≠ 0 := by by_contra! h; subst a; linarith
    -- Multiply by a on both sides
    rw [← mul_left_inj' this, add_mul, div_mul_cancel₀ 1 this] at ha
    -- Solve
    nlinarith
  · -- Show sufficiency
    intro ha
    subst a
    norm_num

-- a + 1 / a is always ≥ 2 when a is positive
lemma l_add_one_div_self {a : ℝ} (ha : 0 < a) : a + 1 / a ≥ 2 := by
  rw [ge_iff_le, ← mul_le_mul_right ha, add_mul, div_mul_cancel₀ 1 (by positivity)]
  suffices (a - 1) ^ 2 ≥ 0 by nlinarith
  nlinarith

-- If a + 1/a + b + 1/b = 4, then both a and b are 1 if a and b are positive.
lemma l_key {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : (a + 1/a) + (b + 1/b) = 4) : a = 1 ∧ b = 1 := by
  -- Invoke the previous lemma
  have : a + 1 / a ≥ 2 := l_add_one_div_self ha
  have : b + 1 / b ≥ 2 := l_add_one_div_self hb
  -- Both terms must equals 2
  have ha' : a + 1 / a = 2 := by linarith
  have hb' : b + 1 / b = 2 := by linarith
  -- Thus, both a and b equal 1.
  rw [l_add_one_div_self_eq_two] at ha'
  rw [l_add_one_div_self_eq_two] at hb'
  tauto

/- Solve the system of equations


$$

\begin{gathered}
\frac{\sqrt{x+z}+\sqrt{x+y}}{\sqrt{y+z}}+\frac{\sqrt{y+z}+\sqrt{x+y}}{\sqrt{x+z}}=14-4 \sqrt{x+z}-4 \sqrt{y+z} \\
\sqrt{x+z}+\sqrt{x+y}+\sqrt{z+y}=4
\end{gathered}

$$
 -/
theorem algebra_219050 {x y z : ℝ} (hx : 0 < √(y + z)) (hy : 0 < √(z + x)) (hz : 0 < √(x + y))
    (h1 : (Real.sqrt (x + z) + Real.sqrt (x + y)) / Real.sqrt (y + z) +
      (Real.sqrt (y + z) + Real.sqrt (x + y)) / Real.sqrt (x + z) =
    14 - 4 * Real.sqrt (x + z) - 4 * Real.sqrt (y + z)) (h2 : Real.sqrt (x + z) + Real.sqrt (x + y) + Real.sqrt (z + y) = 4) :
    x = 2 ∧ y = 2 ∧ z = -1 := by
  -- Substitute variables
  let a := √(x + y)
  let b := √(y + z)
  let c := √(z + x)
  change 0 < a at hz
  change 0 < b at hx
  change 0 < c at hy
  -- Translate into a, b, and c
  conv at h1 =>
    equals (c + a) / b + (b + a) / c = 14 - 4 * c - 4 * b => unfold a b c; ring
  conv at h2 =>
    equals a + b + c = 4 => unfold a b c; ring
  -- Use h2 multiple times
  rw [show c + a = 4 - b by linarith, show b + a = 4 - c by linarith, sub_sub, show 4 * c + 4 * b = 4 * (4 - a) by linarith] at h1
  -- Rewrite h1 to a simple form
  have h1' : 1 / b + 1 / c = a := by
    repeat rw [← div_sub_div_same, div_self (by linarith)] at h1
    rw [show 4 / b = 4 * (1 / b) by rw [← mul_div_assoc]; simp, show 4 / c = 4 * (1 / c) by rw [← mul_div_assoc]; simp] at h1
    linarith
  -- Substitute h1' into h2
  rw [← h1'] at h2
  -- Rewrite h2 to be able to use the key lemma
  conv_lhs at h2 =>
    equals b + 1/b + (c + 1/c) => ring
  -- Obtain b = c = 1
  apply l_key hx hy at h2
  -- Obtain a = 2
  have ha : a = 2 := by rw [h2.1, h2.2] at h1'; simp at h1'; linarith
  -- Solve for x y z
  have hxy : 2 = √(x + y) := by tauto
  have hyz : 1 = √(y + z) := by tauto
  have hzx : 1 = √(z + x) := by tauto
  -- Undo definitions
  unfold a at hz
  unfold b at hx
  unfold c at hy
  -- Positiivty results
  have hxy' : 0 ≤ x + y := by 
    by_contra! hxy'
    apply le_of_lt at hxy'
    rw [← sqrt_eq_zero'] at hxy'
    linarith
  have hyz' : 0 ≤ y + z := by 
    by_contra! hyz'
    apply le_of_lt at hyz'
    rw [← sqrt_eq_zero'] at hyz'
    linarith
  have hzx' : 0 ≤ z + x := by 
    by_contra! hzx'
    apply le_of_lt at hzx'
    rw [← sqrt_eq_zero'] at hzx'
    linarith
  -- Square both sides of each equation
  rw [← sq_eq_sq₀ (by positivity) (by positivity), sq_sqrt (by positivity)] at hxy
  rw [← sq_eq_sq₀ (by positivity) (by positivity), sq_sqrt (by positivity)] at hyz
  rw [← sq_eq_sq₀ (by positivity) (by positivity), sq_sqrt (by positivity)] at hzx
  norm_num at hxy hyz hzx
  -- Solve system of linear equations
  constructor 
  · linarith
  constructor
  · linarith
  · linarith
