import Mathlib

open Finset Set

/- For how many (not necessarily positive) integer values of n is the value of 4000⋅(2/5)^n an integer?
(A) 3(B) 4(C) 6(D) 8(E) 9(A) 3(B) 4(C) 6(D) 8(E) 9 -/
theorem number_theory_96815 : {n : ℤ | ∃ k : ℤ, 4000 * (2 / 5 : ℚ)^n = k}.ncard = 9 := by 
  -- Rewrite the product in terms of prime powers
  have product : ∀ n : ℤ, 4000 * (2/5 : ℚ) ^ n = 2 ^ (5+n) * 5 ^ (3-n) := by
    intro n
    have : (4000 : ℚ) = 2 ^ (5 : ℤ) * 5 ^ (3 : ℤ) := by norm_num
    rw [this]
    rw [zpow_add₀ (by positivity), zpow_sub₀ (by positivity), div_zpow]
    field_simp
    rw [mul_assoc, mul_assoc]
    have pos_32 : 0 < (2 : ℚ) ^ (5 : ℤ) := by positivity
    apply (mul_left_cancel_iff_of_pos pos_32).2
    rw [mul_comm]
  -- Show our set is just the numbers from -5 to 3
  have : {n : ℤ | ∃ k : ℤ, 4000 * (2 / 5 : ℚ)^n = k} = Finset.Icc (-5) 3 := by
    ext x
    constructor
    · rintro ⟨k, hk⟩
      rw [product x] at hk
      simp
      constructor
      · contrapose! hk
        intro h
        -- Need to show that 2^(5+x) * 5 ^(3-x) is not an integer when x < -5
        sorry
      contrapose! hk
      intro h
        -- Need to show that 2^(5+x) * 5 ^(3-x) is not an integer when 3 < x
      sorry
    intro hx
    simp at hx
    rcases hx with ⟨hu, hl⟩
    simp
    rw [product]
    -- Manually proving every x in the interval works
    interval_cases x
    · norm_num; use 390625; rfl
    · norm_num; use 156250; rfl
    · norm_num; use 62500; rfl
    · norm_num; use 25000; rfl
    · norm_num; use 10000; rfl
    · norm_num; use 4000; rfl
    · norm_num; use 1600; rfl
    · norm_num; use 640; rfl
    norm_num; use 256; rfl
  rw [this, ncard_eq_toFinset_card']
  simp
