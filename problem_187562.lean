import Mathlib

/- 20. The function $f(x)$ satisfies $f\left(\frac{x}{y}\right)=f(x)-f(y)$, and $f(x)$ is not identically zero. When $x>1$, $f(x)>0$. Solve the inequality: $f(x)+f\left(x+\frac{1}{2}\right)<0$. -/
theorem algebra_187562 {f : ℝ → ℝ} (h : ∀ x y, f (x / y) = f x - f y) (h' : ∃ x, f x ≠ 0)
    (h'' : ∀ x > 1, f x > 0) :
    {x | f x + f (x + 1 / 2) < 0} = {x | (1 - Real.sqrt 17) / 4 < x ∧ x < 0} := by sorry
