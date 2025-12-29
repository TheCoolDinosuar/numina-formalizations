import Mathlib

open Nat

-- 2 divides the function x * (x + 3)
lemma l_dvd (x : ℕ) : 2 ∣ x * (x + 3) := by
  -- Casework on the parity of x
  have x_res : x % 2 = 0 ∨ x % 2 = 1 := by 
    omega
  rcases x_res with (h | h)
  repeat 
    have h₀ : (x * (x + 3)) % 2 = 0 := by
      -- Use simp to evaluate mod 2
      simp [Nat.mul_mod, Nat.add_mod, h]
    exact Nat.dvd_of_mod_eq_zero h₀

-- Custom induction scheme: To prove P for all 2 ≤ n, it suffices to prove for n = 2 and n = 3, and then proceed with twoStepInduction
lemma l_induction {P : ∀ n, 3 ≤ n → Prop} (three : P 3 (le_refl 3)) (four : P 4 (by norm_num))
    (more : ∀ n h3n, P n h3n → P (n + 1) (by linarith) → P (n + 2) (by linarith)) : ∀ n h3n, P n h3n := by
  sorry

/- Konagin S.

Find $x_{1000}$, if $x_{1}=4, x_{2}=6$, and for any natural $n \geq 3$, $x_{n}$ is the smallest composite number greater than $2 x_{n-1}-x_{n-2}$. -/
theorem number_theory_200465 (x : ℕ → ℕ)
    (hx1 : x 1 = 4) (hx2 : x 2 = 6)
    (hxn : ∀ n ≥ 3, IsLeast {p | ¬Nat.Prime p ∧ p > 2 * x (n - 1) - x (n - 2)} (x n)) :
    x 1000 = 501500 := by
  -- We have an explicit formula for x n
  have formula : ∀ n ≥ 3, x n = n * (n + 3) / 2 := by
    intro n hn
    have hx3 : x 3 = 9 := by
      -- Use n = 3 in hxn
      specialize hxn 3
      -- Rewrite the definition of x n
      conv at hxn =>
        simp
        rw [hx1, hx2]
        norm_num
      apply IsLeast.unique hxn
      -- Claim 9 is the minimum of the set too
      constructor
      · -- Check 9 checks the conditions to be in the set
        norm_num
      · -- Check 9 is the minimum
        unfold lowerBounds
        simp
        -- Since any element in the set is < 8, it must be ≤ 9.
        aesop
      -- Use uniqueness of minimums to get the result
    induction n, hn using l_induction with
    | three => norm_num; tauto
    | four =>
      -- Use n = 4 in hxn
      specialize hxn 4
      -- Rewrite the definition of x n
      conv at hxn =>
        simp
        rw [hx2, hx3]
        norm_num
      norm_num
      -- Use uniqueness of minimums to get the result
      apply IsLeast.unique hxn
      -- Claim 14 is the minimum of the set too
      constructor
      · -- Check 14 checks the conditions to be in the set
        norm_num
      · -- Check 14 is the minimum
        unfold lowerBounds
        simp
        intro a ha ha'
        -- a is either 13 or greater than 13
        have : 13 = a ∨ 13 < a := eq_or_lt_of_le (show 13 ≤ a by linarith)
        rcases this with h | h
        · -- a = 13 violates the primality condition
          have : Nat.Prime a := by rw [← h]; norm_num
          tauto
        · -- Since 13 doesn't work, 14 is the lower bound
          linarith
    | more k hk ih₀ ih₁ =>
      specialize hxn (k + 2) (show k + 2 ≥ 3 by linarith)
      -- Simplify hxn
      conv at hxn =>
        norm_num
        -- Use the induction hypothesis
        rw [ih₀, ih₁]
        -- Rewrite the expression after applying IH
        lhs
        congr
        ext p
        rhs
        lhs
        -- Rewrite to the desired form
        equals (k + 2) * (k + 5) / 2 - 1 =>
          -- Multiply both sides by 2 to remove denmoinators
          rw [← mul_left_inj' (show 2 ≠ 0 by norm_num)]
          rw [Nat.mul_div_cancel' (l_dvd _), Nat.sub_mul, Nat.sub_mul] 
          -- Cancel 2s
          rw [Nat.div_mul_cancel (l_dvd k), Nat.div_mul_cancel (by rw [show 5 = 2 + 3 by norm_num, ← add_assoc]; apply l_dvd)]
          -- Work in ℝ to be able to handle subtractions
          rify
          -- Push cast through the subtractions
          repeat rw [cast_sub (by nlinarith)]
          push_cast
          nlinarith
      rw [add_assoc]
      norm_num
      apply IsLeast.unique hxn
      constructor
      · -- Show that (k + 2) * (k + 5) satisfies the conditions
        simp
        constructor
        · -- Show that (k + 2) * (k + 5) / 2 is composite
          -- Casework on parity of k
          have : (k + 2) % 2 = 0 ∨ (k + 2) % 2 = 1 := by omega
          rcases this with k_even | k_odd
          · -- k is even
            conv_rhs =>
              rhs
              equals ((k + 2) / 2) * (k + 5) =>
                nth_rw 2 [mul_comm]
                rw [← Nat.mul_div_assoc _ (by omega), mul_comm]
            -- It is not prime since it's the product of two factors
            apply Nat.not_prime_mul
            -- Check that the factors aren't trivial
            · omega
            · linarith
          · -- k is odd
            have : (k + 5) % 2 = 0 := by omega
            rw [Nat.mul_div_assoc _ (by omega)]
            -- It is not prime since it's the product of two factors
            apply Nat.not_prime_mul
            -- Check that the factors aren't trivial
            · linarith
            · omega
        · -- Show that (k + 2) * (k + 5) / 2 is large enough
          nlinarith
      · unfold lowerBounds
        simp
        intro a ha ha'
        -- (k + 2) * (k + 5) / 2 is trivially the next number larger than (k + 2) * (k + 5) / 2 - 1
        omega
  -- Use the formula to calculate x 1000
  specialize formula 1000
  norm_num at formula
  tauto
