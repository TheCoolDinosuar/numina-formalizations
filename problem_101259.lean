import Mathlib

/- 9.4 In the thirtieth kingdom, there are three types of coins in circulation: bronze rubles, silver coins worth 9 rubles, and gold coins worth 81 rubles. From the treasury, which contains an unlimited supply of each type of coin, a certain amount was issued with 23 coins, which is less than 700 rubles. Find this amount, given that it is impossible to issue it with a smaller number of coins. -/
theorem number_theory_101259 (b s g k : ℕ) (h₀ : b + s + g = 23) (h₁ : b + 9 * s + 81 * g = k) (h₂ : k < 700)
    (h₃ : ¬∃ x y z, x + y + z < 23 ∧ x + 9 * y + 81 * z = k) :
    k = 647 := by 
  -- There are less than 9 bronze rubles
  have hb : b < 9 := by
    -- Use contradiction
    by_contra! hb
    -- We have a smaller combination
    have : ∃ x y z, x + y + z < 23 ∧ x + 9 * y + 81 * z = k := by
      -- Construction
      use (b - 9) 
      use (s + 1) 
      use g
      -- Convert to integers
      zify
      zify at h₀
      rw [Nat.cast_sub hb]
      -- Prove that the construction is smaller
      constructor
      · ring
        linarith
      -- Prove we have the same amount
      rw [← h₁]
      ring
      norm_cast
    -- Contradicts h₃
    tauto
  -- There are less than 9 silver coins
  have hs : s < 9 := by
    -- Use contradiction
    by_contra! hs
    -- We have a smaller combination
    have : ∃ x y z, x + y + z < 23 ∧ x + 9 * y + 81 * z = k := by
      -- Construction
      use b
      use (s - 9)
      use (g + 1)
      -- Convert to integers
      zify
      zify at h₀
      rw [Nat.cast_sub hs]
      constructor
      · -- Show that this construction is smaller
        ring
        linarith
      -- Prove we get the same amount
      rw [← h₁]
      ring
      norm_cast
    -- Contradicts h₃
    tauto
  -- The number of gold coins is ≥ 7
  have hg : g ≥ 7 := by 
    calc
      g = 23 - (b + s) := by
        -- Bound b + s to make subtraction make sense
        have : b + s ≤ 23 := by linarith
        -- Convert to integers
        zify at h₀
        zify
        rw [Nat.cast_sub this, Nat.cast_add, ← sub_sub]
        rw [show ((23 : ℕ) : ℤ) = (23 : ℤ) by simp]
        linarith
      _ ≥ 23 - (8 + 8) := by gcongr <;> linarith
      _ = 7 := by norm_num
  -- We can't have 8 gold coins
  have hg' : g ≠ 8 := by linarith
  -- So we have 7 gold coins
  have hg'' : g = 7 := by linarith
  -- We then must have 8 bronze and silver, leading to the result
  linarith
