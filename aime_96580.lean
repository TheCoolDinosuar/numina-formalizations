import Mathlib

open Complex Polynomial Real

/- Let P be the product of the roots of z^6+z^4+z^3+z^2+1=0 that have a positive imaginary part, and suppose that P=r(cosθ∘+isinθ∘), where 0<r and 0≤θ<360. Find θ. -/

theorem algebra_96580 (poly : Polynomial ℂ) (hpoly : poly = X^6 + X^4 + X^3 + X^2 + 1) (roots : Finset ℂ) (hroots : (poly.roots).filter (fun z => z.im > 0))
(P : ℂ) (hP : P = ∏ z ∈ roots, z) :
P.arg = 276 := by 
  let Q := (X^2 - X + 1 : Polynomial ℂ)
  let R := (X^4 + X^3 + X^2 + X + 1 : Polynomial ℂ)
  have factorization : poly = Q * R := by
    rw [hpoly]
    ring
  have Q_roots : Q.roots = {1/2 + 3^(1/2) * I, 1/2 - 3^(1/2) * I} := by sorry
  have R_roots : R.roots = {exp (2 * π * I / 5), exp (4 * π * I / 5), exp (6 * π * I / 5), exp (8 * π * I / 5)} := by sorry
  have poly_roots : poly.roots = Q.roots + R.roots := by
    rw [factorization]
    apply roots_mul
    rw [← factorization, hpoly]
    intro h
