import Mathlib

open Nat

/- The number 21!=51,090,942,171,709,440,000 has over 60,000 positive integer divisors. One of them is chosen at random. What is the probability that it is odd?
(A) 1/21(B) 1/19(C) 1/18(D) 1/2(E) 11/21 -/

theorem number_theory_97721 : {x | Odd x ∧ x ∈ Nat.divisors (Nat.factorial 21)}.ncard = (Nat.divisors (Nat.factorial 21)).card / 19 := by
  -- Factor 21!
  have factorial : factorial 21 = 2^18 * 3^9 * 5^4 * 7^3 * 11 * 13 * 17 * 19 := by repeat rw [factorial]; norm_num
  have primes_21 : primeFactors 21! = {2, 3, 5, 7, 11, 13, 17, 19} := by
    rw [factorial]
    repeat rw [primeFactors_mul (by linarith) (by linarith)]
    · repeat rw [primeFactors_pow_succ]
      repeat rw [Prime.primeFactors (by norm_num)]
      rfl
  have factorization_21 : 21!.factorization 2 = 18 ∧ 21!.factorization 3 = 9 ∧ 21!.factorization 5 = 4 ∧ 21!.factorization 7 = 3 ∧ 21!.factorization 11 = 1 ∧ 21!.factorization 13 = 1 ∧ 21!.factorization 17 = 1 ∧ 21!.factorization 19 = 1 := by
    rw [factorial]
    repeat rw [Nat.factorization_mul (by linarith) (by linarith)]
    repeat rw [factorization_pow]
    norm_num
  -- Rewrite goal
  rw [card_divisors (by linarith), primes_21]
  -- Introduce facts about odd part of 21!
  have big_odd : Odd (3^9 * 5^4 * 7^3 * 11 * 13 * 17 * 19) := by 
    use 97448238700312
    norm_num
  have big_odd_factor : 194896477400625 = 3^9 * 5^4 * 7^3 * 11 * 13 * 17 * 19 := by linarith

  have odd_divisor (x : ℕ) : Odd x ∧ x ∈ divisors 21! ↔ x ∈ divisors (3^9 * 5^4 * 7^3 * 11 * 13 * 17 * 19) := by
    constructor
    · rintro ⟨odd_x, x_div⟩
      --contrapose! odd_x
      --rw [not_odd_iff_even]
      rw [factorial, mem_divisors] at x_div
      rcases x_div.1 with ⟨k, hk⟩ 
      rw [mem_divisors]
      have : k.factorization 2 = 18 := by
        have odd : x.factorization 2 = 0 := by
          apply factorization_eq_zero_of_not_dvd
          exact Odd.not_two_dvd_nat odd_x
        rw [← factorial] at hk
        have : 21!.factorization 2 = (x * k).factorization 2 := by rw [hk]
        rw [factorization_mul, factorization_21.1] at this
        · dsimp at this
          rw [odd] at this
          linarith
        · intro hx
          rw [hx] at odd_x
          exact not_odd_zero odd_x
        intro hk'
        rw [hk', mul_zero] at hk
        contrapose! hk
        positivity
      constructor
      · use k / (2^(k.factorization 2))
        rw [this, ← (Nat.mul_div_assoc x), ← hk]
        simp
        rw [Prime.pow_dvd_iff_le_factorization (by norm_num)]
        linarith
        intro hk'; rw [hk'] at hk; contrapose! hk; positivity
      positivity
    intro hx
    constructor
    · rw [mem_divisors] at hx
      apply Odd.of_dvd_nat big_odd hx.1
      
  -- Develop an equivalent condition for odd divisors
  have lhs : {x | Odd x ∧ x ∈ 21!.divisors} = divisors (3^9 * 5^4 * 7^3 * 11 * 13 * 17 * 19) := by
    ext x
    constructor
    · intro hx
      dsimp at hx
      rw [odd_divisor x] at hx
      exact hx
    intro hx
    constructor
    · simp at hx
      rw [big_odd_factor] at hx
      exact Odd.of_dvd_nat big_odd hx
    simp at hx
    rw [big_odd_factor] at hx
    rw [factorial, mem_divisors]
    constructor
    · rcases hx with ⟨k, hk⟩
      use 2^18 * k
      rw [← mul_assoc x, mul_comm x, mul_assoc _ x, ← hk]
      simp
    positivity
  rw [lhs, Set.ncard_eq_toFinset_card']
  simp [factorization_21]
  clear factorization_21
  have primes_194896477400625 : (194896477400625).primeFactors = {3, 5, 7, 11, 13, 17, 19} := by
    rw [big_odd_factor]
    repeat rw [primeFactors_mul (by linarith) (by linarith)]
    · repeat rw [primeFactors_pow_succ]
      repeat rw [Prime.primeFactors (by norm_num)]
      rfl
  have factorization : (194896477400625).factorization 3 = 9 ∧ (194896477400625).factorization 5 = 4 ∧ (194896477400625).factorization 7 = 3 ∧ (194896477400625).factorization 11 = 1 ∧ (194896477400625).factorization 13 = 1 ∧ (194896477400625).factorization 17 = 1 ∧ (194896477400625).factorization 19 = 1 := by
    rw [big_odd_factor]
    repeat rw [Nat.factorization_mul (by linarith) (by linarith)]
    repeat rw [factorization_pow]
    norm_num
  rw [card_divisors (by linarith), primes_194896477400625]
  simp [factorization]
  
