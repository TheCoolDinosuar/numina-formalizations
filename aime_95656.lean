import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Exponential

open Real

/- Let $A,B,C$ be angles of a triangle with
\begin{align*} \cos^2 A + \cos^2 B + 2 \sin A \sin B \cos C &= \frac{15}{8} \text{ and} \\ \cos^2 B + \cos^2 C + 2 \sin B \sin C \cos A &= \frac{14}{9} \end{align*}
There are positive integers $p$, $q$, $r$, and $s$ for which 
$$
\cos^2 C + \cos^2 A + 2 \sin C \sin A \cos B = \frac{p-q\sqrt{r}}{s},
$$
 where $p+q$ and $s$ are relatively prime and $r$ is not divisible by the square of any prime.  Find $p+q+r+s$. -/
theorem algebra_95656 (A B C : Real) (h₀ : A ∈ Set.Ioo 0 (π/2))
    (h₁ : B ∈ Set.Ioo 0 π) (h₂ : C ∈ Set.Ioo 0 (π/2)) (h₃ : A + B + C = π)
    (h₄ : cos A ^ 2 + cos B ^ 2 + 2 * sin A * sin B * cos C = 15 / 8)
    (h₅ : cos B ^ 2 + cos C ^ 2 + 2 * sin B * sin C * cos A = 14 / 9) :
    cos C ^ 2 + cos A ^ 2 + 2 * sin C * sin A * cos B = (111 - 4*sqrt 35) / 72 := by
  -- Let x be the value we are trying to find
  let x := cos C ^ 2 + cos A ^ 2 + 2 * sin C * sin A * cos B
  -- Add two equations and simplify
  have eqn1 : cos B ^ 2 + cos C ^ 2 = x - 1/8 := by
    have this : 2 * cos A ^ 2 + cos B ^ 2 + cos C ^ 2 + 2 * sin A * (sin B * cos C + cos B * sin C) = 15/8 + x := by linarith
    rw [← sin_add] at this
    rw [← sin_pi_sub (B + C)] at this
    rw [show π - (B + C) = A by linarith] at this
    have rewrite : 2 * cos A ^ 2 + cos B ^ 2 + cos C ^ 2 + 2 * sin A * sin A = cos B ^ 2 + cos C ^ 2 + 2 * (cos A ^ 2 + sin A ^ 2) := by linarith
    rw [rewrite] at this
    simp at this
    linarith
  -- Add two equations and simplify
  have eqn2 : cos B ^ 2 + cos A ^ 2 = x - 4/9 := by
    have this : 2 * cos C ^ 2 + cos B ^ 2 + cos A ^ 2 + 2 * sin C * (sin B * cos A + cos B * sin A) = 14/9 + x := by linarith
    rw [← sin_add] at this
    rw [← sin_pi_sub (B + A)] at this
    rw [show π - (B + A) = C by linarith] at this
    have rewrite : 2 * cos C ^ 2 + cos B ^ 2 + cos A ^ 2 + 2 * sin C * sin C = cos B ^ 2 + cos A ^ 2 + 2 * (cos C ^ 2 + sin C ^ 2) := by linarith
    rw [rewrite] at this
    simp at this
    linarith
  -- Add two equations and simplify
  have eqn3 : cos A ^ 2 + cos C ^ 2 = 14/9 - 1/8 := by
    have this : 2 * cos B ^ 2 + cos A ^ 2 + cos C ^ 2 + 2 * sin B * (sin A * cos C + cos A * sin C) = 14/9 + 15/8 := by linarith
    rw [← sin_add] at this
    rw [← sin_pi_sub (A + C)] at this
    rw [show π - (A + C) = B by linarith] at this
    have rewrite : 2 * cos B ^ 2 + cos A ^ 2 + cos C ^ 2 + 2 * sin B * sin B = cos A ^ 2 + cos C ^ 2 + 2 * (cos B ^ 2 + sin B ^ 2) := by linarith
    rw [rewrite] at this
    simp at this
    linarith
  -- Subtract eqn1 - eqn2
  have eqn4: cos C ^ 2 - cos A ^ 2 = 4/9 - 1/8 := by linarith
  -- Solve for cos A
  have cos_a : cos A = sqrt (5/9) := by
    have cos_a_sq : cos A ^ 2 = 5/9 := by linarith
    -- Show cos A ≥ 0
    refine Eq.symm ((fun {x y} hx hy => (sqrt_eq_iff_mul_self_eq hx hy).mpr) ?_ ?_ ?_)
    · positivity
    · apply cos_nonneg_of_mem_Icc
      rw [Set.mem_Ioo] at h₀
      simp
      exact ⟨(by linarith), (by linarith)⟩
    rw [← cos_a_sq, pow_two]
  -- Solve for sin A
  have sin_a : sin A = 2/3 := by 
    have : sin A ^ 2 = (2/3)^2 := by linarith [sin_sq_add_cos_sq A]
    -- Fill in the sorry by showing that A ∈ [0, π]
    exact (sq_eq_sq₀ (show 0 ≤ sin A by exact sin_nonneg_of_mem_Icc (by sorry)) (show 0 ≤ 2/3 by positivity)).mp this
  -- Solve for cos C ^ 2
  have cos_c_sq : cos C ^ 2 = 7/8 := by linarith
  -- Solve for cos C
  have cos_c : cos C = sqrt (7/8) := by
    -- Prove cos C ≥ 0
    refine Eq.symm ((fun {x y} hx hy => (sqrt_eq_iff_mul_self_eq hx hy).mpr) ?_ ?_ ?_)
    · positivity
    · apply cos_nonneg_of_mem_Icc
      rw [Set.mem_Ioo] at h₂
      simp
      exact ⟨(by linarith), (by linarith)⟩
    rw [← cos_c_sq, pow_two]
  -- Solve for sin C
  have sin_c : sin C = sqrt (1/8) := by
    -- Solve for sin C ^ 2
    have : sin C ^ 2 = 1/8 := by linarith [sin_sq_add_cos_sq C]
    refine Eq.symm ((fun {x y} hx hy => (sqrt_eq_iff_eq_sq hx hy).mpr) ?_ ?_ (id (Eq.symm this)))
    · positivity
    -- Fill in the sorry by showing that C ∈ [0, π]
    exact sin_nonneg_of_mem_Icc (by sorry)
  -- Solve for sin B
  have sin_b : sin B = (sqrt 5 + sqrt 28) / sqrt 72 := by
    rw [← sin_pi_sub, show π - B = A + C by linarith, sin_add, cos_a, cos_c, sin_a, sin_c]
    -- Fill in the sorry by finishing the computation
    sorry
  -- Solve for cos B ^ 2
  have cos_b_sq : cos B ^ 2 = (39 - 4 * sqrt 35) / 72 := by
    rw [cos_sq', sin_b]
    -- Fill in the sorry by finishing the computation
    sorry
  have x_val : x = (111 - 4 * sqrt 35) / 72 := by
    rw [cos_b_sq, cos_c_sq] at eqn1
    linarith
  unfold x at x_val
  rw [x_val]
