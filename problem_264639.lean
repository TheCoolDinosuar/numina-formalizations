import Mathlib

lemma l_a_periodic {k : ℕ} {a : ℕ → ℝ} (han : ∀ n ≥ 2, a (n + 1) = ((Real.sqrt 6 - Real.sqrt 2) / 2) * a n - a (n - 1)) :
    a (k + 24) = a k := by
  repeat rw [han (by norm_num)]

/- 7. The sequence $\left\{a_{n}\right\}$ satisfies:

$$

\begin{array}{l}
a_{1}=0, a_{2}=1, \\
a_{n+1}=\frac{\sqrt{6}-\sqrt{2}}{2} a_{n}-a_{n-1}(n \geqslant 2) .
\end{array}

$$


Then $a_{2019}=$ -/
theorem algebra_264639 {a : ℕ → ℝ} (ha1 : a 1 = 0) (ha2 : a 2 = 1)
    (han : ∀ n ≥ 2, a (n + 1) = ((Real.sqrt 6 - Real.sqrt 2) / 2) * a n - a (n - 1)) :
    a 2019 = (Real.sqrt 6 - Real.sqrt 2) / 2 := by

