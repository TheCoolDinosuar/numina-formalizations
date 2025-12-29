import Mathlib

/- For given values of $a, b, c$ and $d$, it turned out that the graphs of the functions $y=2 a+\frac{1}{x-b}$ and $y=2 c+\frac{1}{x-d}$ have exactly one common point. Prove that the graphs of the functions $y=2 b+\frac{1}{x-a}$ and $y=2 d+\frac{1}{x-c}$ also have exactly one common point. -/
theorem algebra_198625 {a b c d : ℝ} (ha : a ≠ b) (hb : a ≠ d) (hc : c ≠ b)
    (hd : c ≠ d) (h : ∃! x, 2 * a + 1 / (x - b) = 2 * c + 1 / (x - d)) :
    ∃! x, 2 * b + 1 / (x - a) = 2 * d + 1 / (x - c) := by
  -- The given condition is equivalent to the condition (a - c) * (b - d) = 2
  have equiv_condition : (a - c) * (b - d) = 2 := by
    -- Split h to get an x, condition on x, and uniqueness
    obtain ⟨x, hx, hx'⟩ := h
