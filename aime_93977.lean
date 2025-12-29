import Mathlib

/- There exist r unique nonnegative integers n_1 > n_2 > ... > n_r and r unique integers a_k (1 <= k <= r) with each a_k either 1 or -1 such that
   a_1*3^n_1 + a_2*3^(n_2) + ... + a_r * 3^(n_r) = 2008.
   Find n_1 + n_2 + ... + n_r. -/
theorem number_theory_93977 (r : ℕ) (n : Fin r → ℕ) (a : Fin r → ℤ)
(h₀ : ∀ i j, i < j → n i > n j) (h₁ : ∀ k, a k = 1 ∨ a k = -1)
(h₂ : ∑ i, a i * 3 ^ n i = 2008) :
∑ i, n i = 21 := by
  have r_val : r = 5 := by sorry
  have n_val : n ⟨0, (by linarith)⟩ = 7 ∧ 
               n ⟨1, (by linarith)⟩ = 5 ∧
               n ⟨2, (by linarith)⟩ = 4 ∧
               n ⟨3, (by linarith)⟩ = 3 ∧
               n ⟨4, (by linarith)⟩ = 2 ∧
               n ⟨5, (by linarith)⟩ = 0
               
