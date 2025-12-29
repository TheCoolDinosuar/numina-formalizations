import Mathlib

/- Let
P(x)=x^2022+x^1011+1.

Which of the following polynomials is a factor of P(x)P(x)?
(A) x^2−x+1(B) x^2+x+1(C) x^4+1(D) x^6−x^3+1(E) x^6+x^3+1 -/
theorem algebra_95199 {P : Polynomial ℤ} (hP : P = X^2022 + X^1011 + 1) :
(X^6 + X^3 + 1) ∣ P := by
  rw [hP]
  have P_ratfunc : P = (X^3033 - 1) / (X^1011 - 1)
