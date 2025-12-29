import Mathlib

open Matrix Real

/- A sequence (a_1, b_1), (a_2, b_2), (a_3, b_3), ... of points in the coordinate plane satisfies
  (a_(n+1), b_(n+1)) = (sqrt(3)a_n-b_n, sqrt(3)b_n+a_n) for n=1,2,3.... Suppose that (a_100, b_100)=(2,4). What is a_1+b_1?
  (A) -1/2^97 (B) -1/2^99 (C) 0 (D) 1/2^98 (E) 1/2^96 -/
  
theorem algebra_92933 (a b : ℕ → ℝ) (h₀ : ∀ n, a (n + 1) = Real.sqrt 3 * a n - b n)
(h₁ : ∀ n, b (n + 1) = Real.sqrt 3 * b n + a n) (h₂ : a 100 = 2) (h₃ : b 100 = 4) :
a 1 + b 1 = 1 / 2 ^ 98 := by 
  -- Define our two recursions in terms of matrix exponentiation
  let c (n : ℕ) : Matrix (Fin 2) (Fin 1) ℝ :=
    ![![a n], ![b n]]
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    ![![sqrt 3, -1], ![1, sqrt 3]]
  have c_recursion (n : ℕ) : c (n + 1) = M * (c n) := by
    apply ext
    intro i j
    match i with
    | ⟨0, _⟩ =>
      match j with
      | ⟨0, _⟩ => sorry
    | ⟨1, _⟩ => 
      match j with
      | ⟨0, _⟩ => sorry
    --simp [h₀, mul_apply, Fin.sum_univ_succ]
  sorry
