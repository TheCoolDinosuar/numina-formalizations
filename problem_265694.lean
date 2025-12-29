import Mathlib

open Nat 

/- Example 5 (2003 British Mathematical Olympiad)
Given $34!=295232799 c d 96041408476186096435 a b 000000$, find the values of the digits $a, b, c, d$.
 -/
theorem number_theory_265694 (a b c d : ℕ) (ha : a < 10) (hb : b < 10)
    (hc : c < 10) (hd : d < 10)
    (h : digits 10 (Nat.factorial 34) = [0, 0, 0, 0, 0, 0, b, a, 5, 3, 4, 6, 9, 0, 6, 8, 1, 6, 7, 4, 8, 0, 4, 1, 4, 0, 6, 9, d, c, 9, 9, 7, 2, 3, 2, 5, 9, 2]) :
    a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 3 := by
  -- Prime factorize 34!
  have factorization : Nat.factorial 34 = 2 ^ 32 * 3 ^ 15 * 5 ^ 7 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 17 ^ 2 * 19 * 23 * 29 * 31 := by decide
  -- 10 ^ 7 divides 34!, so b = 0
  have b_div : 10 ^ 7 ∣ Nat.factorial 34 := by omega
  have h₀ : ∃ m, Nat.factorial 34 = 10 ^ 7 * m := by use Nat.factorial 34 / 10 ^ 7; omega
  rcases h₀ with ⟨m, hm⟩
  -- Divide 34! by 10 ^ 7 and analyze the result
  have h₁ : _ := @digits_base_pow_mul 10 7 m (show 1 < 10 by norm_num) (by omega)
  rw [← hm, h] at h₁ 
  simp at h₁
  have h₂ : b = 0 := by
    tauto
  -- Since 8 divides m, the last three digits of m are divisible by 8
  have h₃ : 8 ∣ m % 1000 := by omega
  have h₄ : digits 10 (m % 1000) = [a, 5, 3] := by 
    sorry
  have h₅ : 8 ∣ (ofDigits 10 [a, 5, 3]) := by sorry
  -- Show that if 8 divides the last 3 digits, then a = 2
  have h₆ : a = 2 := by
    interval_cases a
    -- The third goal is correct, while the others all lead to contradiction
    pick_goal 3
    · rfl
    all_goals
      exfalso
      rw [ofDigits, ofDigits, ofDigits, ofDigits] at h₅
      norm_num at h₅
  rw [h₆, h₂] at h₁
  simp at h₁ 
  -- Use 9 divisibility rule to obtain that c + d is 3 mod 9
  have h₇ : 9 ∣ m := by omega
  rw [nine_dvd_iff, ← h₁] at h₇
  simp at h₇
  rw [show 2 + (5 + (3 + (4 + (6 + (9 + (6 + (8 + (1 + (6 + (7 + (4 + (8 + (4 + (1 + (4 + (6 + (9 + (d + (c + 48))))))))))))))))))) = 141 + (c + d) by linarith] at h₇
  -- Show that c + d must be 3 or 12 by bounding
  have h₈ : c + d = 3 ∨ c + d = 12 := by
    have : c + d ≤ 18 := by linarith
    interval_cases c + d
    all_goals
      omega
  -- Use 11 divisibility rule to obtain that c - d is 8 or -3
  have h₉ : 11 ∣ m := by omega
  rw [eleven_dvd_iff, ← h₁] at h₉
  simp at h₉
  rw [show 2 - (5 - (3 - (4 - (6 - (9 - (8 - (1 - (6 - (7 - (4 - (8 - (1 - (4 - (9 - ((d : ℤ) - ((c : ℤ) - 4)) - 6)) - 4)))))) - 6)))))) = (c : ℤ) - (d : ℤ) - 19 by linarith] at h₉
  have h₁₀ : (c : ℤ) - d = 8 ∨ (c : ℤ) - d = -3 := by
    -- Use bounding
    have : (c : ℤ) - d ≤ 9 := by linarith
    have : (c : ℤ) - d ≥ -9 := by linarith
    interval_cases (c : ℤ) - d
    all_goals
      omega
  -- Now do case work on four possibilities to see which is the right possibility
  rcases h₈ with h1 | h1
  rcases h₁₀ with h2 | h2
  all_goals zify at h1
  -- The second case is the right one, while the rest are impossible
  pick_goal 2
  · have : c = 0 := by linarith
    have : d = 3 := by linarith
    -- We finally find all values of a, b, c, and d and conclude
    tauto
  -- Show that any other possibility is impossible
  all_goals
    exfalso
    omega
