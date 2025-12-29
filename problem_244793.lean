import Mathlib.Data.Real.Basic

/- 1. Let $m$ and $n$ be positive numbers. Prove that


$$

\begin{aligned}
& x_{1}=x_{3}=x_{5}=\ldots=x_{99}=m \\
& x_{2}=x_{4}=x_{6}=\ldots=x_{100}=n
\end{aligned}

$$


is the unique solution to the system of equations


$$

\begin{aligned}
& n x_{1}=x_{2} x_{3}=x_{4} x_{5}=\ldots=x_{98} x_{99}=m x_{100} \\
& x_{1}+x_{2}=x_{3}+x_{4}=x_{5}+x_{6}=\ldots=x_{99}+x_{100}=m+n
\end{aligned}

$$


where all numbers $x_{1}, x_{2}, \ldots, x_{100}$ are positive. -/
theorem algebra_244793 (m n : ℝ) (hm : 0 < m) (hn : 0 < n)
    (x : Fin 100 → ℝ) (hx : ∀ i, 0 < x i)
    (h1 : ∀ i, n * x i = x ((i + 1) % 100) * x ((i + 2) % 100))
    (h2 : ∀ i, x i + x ((i + 1) % 100) = m + n) :
    ∀ i, x i = if i % 2 = 0 then m else n := by sorry
