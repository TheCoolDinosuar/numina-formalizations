import Mathlib

/- [ Decimal numeral system ] [Examples and counterexamples. Constructions

## Authors: Khenoarov R.G, Bogdanov I.I.

There are 19 cards. Is it possible to write a non-zero digit on each card so that from these cards exactly one 19-digit number divisible by 11 can be formed?

# -/
theorem number_theory_198314 :
    ∃ d : List ℕ, (∀ i < 19, d[i]! ≠ 0 ∧ d[i]! < 10) ∧
      ∃! n, n % 11 = 0 ∧ (Nat.digits 10 n).length = 19 ∧
        (∀ i < 19, (Nat.digits 10 n)[i]! = d[i]!) := by 
  -- We use ten 2s and nine 1s as our consttructioon
  use [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2]
  constructor
  · -- Prove that our construction only contains numbers from 1 to 9
    decide
  -- Now we show that there's a unique multiple of 11 formed from these digits
  -- Provide an explicit construction
  use 2121212121212121212
  constructor
  · simp
  -- Show uniqueness
  intro y
  simp
  rintro hy h hi
