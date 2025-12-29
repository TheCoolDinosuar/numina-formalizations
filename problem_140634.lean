import Mathlib

/- Example 3 Find all values of $a$ such that the roots $x_{1}, x_{2}, x_{3}$ of the polynomial $x^{3}-6 x^{2}+a x+a$ satisfy 

$$

\left(x_{1}-3\right)^{2}+
\left(x_{2}-3\right)^{3}+\left(x_{3}-3\right)^{3}=0 \text {. }

$$

(1983 Austrian Olympiad Problem) -/
theorem algebra_140634 (a : ℝ) (h : ∃ x1 x2 x3, x1 ≠ x2 ∧ x2 ≠ x3 ∧ x3 ≠ x1 ∧
    x1^3-6*x1^2+a*x1+a=0 ∧ x2^3-6*x2^2+a*x2+a=0 ∧ x3^3-6*x3^2+a*x3+a=0 ∧
    (x1-3)^3+(x2-3)^3+(x3-3)^3=0) : a=-9 := by
  rcases h with ⟨p, q, r, h₀, h₁, h₂, hp, hq, hr, h⟩
  -- Shift by 3
  let p' := p - 3
  let q' := q - 3
  let r' := r - 3
  -- Change the condition
  change p' ^ 3 + q' ^ 3 + r' ^ 3 = 0 at h
  -- Show that p', q', r' are roots of new polynomial
  have : p = p' + 3 := by unfold p'; linarith
  rw [this] at hp
  clear this
  have : q = q' + 3 := by unfold q'; linarith
  rw [this] at hq
  clear this
  have : r = r' + 3 := by unfold r'; linarith
  rw [this] at hr
  clear this
