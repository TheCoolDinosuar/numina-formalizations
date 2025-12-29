import Mathlib

open Nat

-- Show that under the conditions of the question, d ∣ 2024 ^ 2 - 1
lemma l_key {m n d : ℕ} (h : Nat.Coprime m n) (hd : d ∣ m + 2024 * n ∧ d ∣ n + 2024 * m) : d ∣ 2024 ^ 2 - 1 := by
  let k := 2024 ^ 2 - 1
  -- Show that d ∣ m * k
  have dvd1 : d ∣ m * k := by
    rw [show m * k = 2024 * (n + 2024 * m) - (m + 2024 * n) by omega]
    -- Multiply n + 2024 * m by 2024
    have : d ∣ 2024 * (n + 2024 * m) := by
      rcases hd.2 with ⟨x, hx⟩
      use 2024 * x
      linarith
    apply Nat.dvd_sub (by linarith) this hd.1
  -- Show that d ∣ n * k
  have dvd2 : d ∣ n * k := by
    rw [show n * k = 2024 * (m + 2024 * n) - (n + 2024 * m) by omega]
    -- Multiply n + 2024 * m by 2024
    have : d ∣ 2024 * (m + 2024 * n) := by
      rcases hd.1 with ⟨x, hx⟩
      use 2024 * x
      linarith
    apply Nat.dvd_sub (by linarith) this hd.2
  -- Show that d divides the gcd of m * k and n * k
  have dvd_gcd : d ∣ Nat.gcd (m * k) (n * k) := Nat.dvd_gcd dvd1 dvd2
  -- Show that the gcd of m and n is 1
  have gcd_eq_one : Nat.gcd m n = 1 := by rw [coprime_iff_gcd_eq_one] at h; tauto
  -- Show that the gcd of m * k and n * k is k
  have gcd_eq_k : Nat.gcd (m * k) (n * k) = k := by rw [gcd_mul_right, gcd_eq_one]; simp
  rw [gcd_eq_k] at dvd_gcd
  -- Conclude
  tauto

/- 3. It is known that for some positive coprime numbers $m$ and $n$, the numbers $m+2024 n$ and $n+2024 m$ have a common prime divisor $d>7$. Find the smallest possible value of the number $d$ under these conditions. -/
theorem number_theory_134322 :
    IsLeast {d : ℕ | ∃ m n, d.Prime ∧ d > 7 ∧ m > 0 ∧ n > 0 ∧ Nat.Coprime m n ∧ d ∣ m + 2024 * n ∧ d ∣ n + 2024 * m} 17 := by
  constructor
  · -- Prove that 17 is attained
    simp
    constructor
    · -- Prove 17 is prime
      norm_num
    · -- Provide an explicit construction
      -- Use (m, n) = (16, 1)
      use 16
      constructor
      · norm_num
      use 1
      -- Verify conditions
      norm_num
  · -- Prove that 17 is the smallest
    unfold lowerBounds
    simp
    intro d prime_d hd m hm n hn h₀ h₁ h₂
    -- Use the key lemma
    have hd' : _ := l_key h₀ ⟨h₁, h₂⟩
    -- Factor 2024 ^ 2 - 1
    rw [show 2024 ^ 2 - 1 = 2023 * 2025 by norm_num] at hd'
    -- Show equality is actually the case
    apply le_of_eq
    -- Split the divisibility condition
    apply (Nat.Prime.dvd_mul prime_d).mp at hd'
    cases hd' with
    | inl hd' =>
      -- So we are in the case that d divides 2023.
      -- Now, d divides 2023. Since d is prime, d must be a prime factor of 2023. Since 2023 = 7 * 17^2, the prime factors are 7 and 17. But we know d > 7. So d could be 17.
      have : d ∣ 7 * 17^2 := by
        norm_num
        tauto
      apply (Nat.Prime.dvd_mul prime_d).mp at this
      -- Casework on which prime power d divides
      cases this with
      | inl hd'' =>
        -- So d divides 7 but this is a size contradiction
        apply le_of_dvd (by positivity) at hd''
        linarith
      | inr hd'' =>
        -- So d divides 17^2. Then d must be 17. Since 17 is prime, and 17^2 = 289. So d could be 17.
        symm
        exact prime_eq_prime_of_dvd_pow prime_d (by norm_num) hd''
    | inr hd'' =>
      -- So we are in the case that d divides 2025.
      -- Now, d divides 2025. Since d is prime, d must be a prime factor of 2025. Since 2025 = 3^4 * 5^2, the prime factors are 3 and 5. Both of which are less than 7. So this contradicts d > 7.
      rw [show 2025 = 3^4 * 5^2 by norm_num] at hd''
      apply (Nat.Prime.dvd_mul prime_d).mp at hd''
      cases hd'' with
      | inl hd'' =>
        -- So d divides 3^4. Then d must be 3. But 3 < 7, contradicts d > 7.
        have h10 : d = 3 := prime_eq_prime_of_dvd_pow prime_d (by norm_num) hd''
        -- Contradiction
        linarith
      | inr hd'' =>
        -- So d divides 5^2. Then d must be 5. But 5 < 7, contradicts d > 7.
        have h10 : d = 5 := prime_eq_prime_of_dvd_pow prime_d (by norm_num) hd''
        -- Contradiction
        linarith
