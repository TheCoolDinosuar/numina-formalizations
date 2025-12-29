import Mathlib
set_option maxHeartbeats 500000
open Finset Nat

/- The sum of all positive integers $m$ such that $\frac{13!}{m}$ is a perfect square can be written as $2^a3^b5^c7^d11^e13^f,$ where $a,b,c,d,e,$ and $f$ are positive integers. Find $a+b+c+d+e+f.$ -/
theorem number_theory_98646 : ∃ a b c d e f : ℕ, a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧ e > 0 ∧ f > 0 ∧ ∑ᶠ m ∈ {x | 0 < x ∧ x ∣ Nat.factorial 13 ∧ IsSquare (Nat.factorial 13 / x)}, m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f := by 
  use 1; use 2; use 1; use 3; use 1; use 4;
  -- Clear all the positivity goals
  repeat 
    constructor; positivity;
  -- Factor 13!
  have factor_13f : factorial 13 = 2^10 * 3^5 * 5^2 * 7 * 11 * 13 := by repeat apply factorial_succ
  -- Prove that m has a certain form to its prime factorization.
  have square_if (m : ℕ) : 0 < m ∧ m ∣ factorial 13 ∧ IsSquare (factorial 13 / m) ↔ (∃ x y z : ℕ, x ≤ 5 ∧ y ≤ 2 ∧ z ≤ 1 ∧ m = 2^(2*x) * 3^(1 + 2*y) * 5^(2*z) * 7 * 11 * 13) := by
    -- Prove that if m works, it has a certain prime factorization.
    constructor 
    · rintro ⟨m_pos, m_dvd, hm⟩
      rw [factor_13f] at hm m_dvd
      -- Use the prime factorization of m
      have factor_m : ∃ a b c d e f : ℕ, m = 2^a * 3^b * 5^c * 7^d * 11^e * 13^f := by sorry
      rcases factor_m with ⟨a, b, c, d, e, f, h⟩
      rcases hm with ⟨r, hr⟩
      -- Use the prime factorization of r
      have factor_r : ∃ s t u : ℕ, r = 2^s * 3^t * 5^u := by sorry
      rcases factor_r with ⟨s, t ,u, h'⟩
      rw [h'] at hr
      use 5 - s; use 2 - t; use 1 - u
      -- Prove bounds
      constructor
      · norm_num
      constructor
      · norm_num
      constructor
      · norm_num
      -- Use hr and rearrange to solve for m
      sorry
    -- Prove that if m is of the correct form, it works.
    rintro ⟨x, y, z, hx, hy, hz, hm⟩
    -- Show positivity
    constructor
    · rw [hm]
      positivity
    -- Show divisibility
    constructor
    · interval_cases x
      all_goals
        interval_cases y
        all_goals
        interval_cases z
        all_goals
          rw [hm]
          norm_num
          omega
    -- Show you get a perfect square
    rw [IsSquare, hm, factor_13f]
    use 2 ^ (5-x) * 3 ^ (2-y) * 5 ^ (1-z)
    interval_cases x
    all_goals
      interval_cases y
      all_goals
      interval_cases z
      all_goals
        norm_num
  -- Rewrite our set in terms of the prime factorization
  have : {m | 0 < m ∧ m ∣ Nat.factorial 13 ∧ IsSquare (Nat.factorial 13 / m)} = {m | ∃ x y z : ℕ, x ≤ 5 ∧ y ≤ 2 ∧ z ≤ 1 ∧ m = 2^(2*x) * 3^(1 + 2*y) * 5^(2*z) * 7 * 11 * 13} := by
    ext x
    exact square_if x
  rw [this]
  -- Construct a bijection from our set to a subset of N x N x N
  have bijection : Set.BijOn (λ m ↦ ⟨(Nat.factorization m 2)/2, (Nat.factorization m 3 - 1)/2, (Nat.factorization m 5)/2⟩) {m | ∃ x y z : ℕ, x ≤ 5 ∧ y ≤ 2 ∧ z ≤ 1 ∧ m = 2^(2*x) * 3^(1 + 2*y) * 5^(2*z) * 7 * 11 * 13} (range 6 ×ˢ range 3 ×ˢ range 2) := by
    rw [Set.BijOn]
    constructor
    · rw [Set.MapsTo]
      intro m hm
      rcases hm with ⟨x, y, z, hx, hy, hz, hm⟩
      rw [hm]
      simp
      norm_num
      constructor; linarith; constructor; linarith; linarith
    constructor
    -- Prove injectivity
    · rw [Set.InjOn]
      intro m hm n hn
      rcases hm with ⟨x, y, z, hx, hy, hz, hm⟩
      rcases hn with ⟨a, b, c, ha, hb, hc, hn⟩
      rw [hm, hn]
      simp
      norm_num
      intro h₁ h₂ h₃
      rw [h₁, h₂, h₃]
    -- Prove surjectivity
    rw [Set.SurjOn]
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    simp at hx; simp at hy; simp at hz; simp
    use 2^(2*x) * 3^(1 + 2*y) * 5^(2*z) * 7 * 11 * 13
    constructor
    · use x; constructor; linarith
      use y; constructor; linarith
      use z; constructor; linarith
      rfl
    constructor
    · simp; norm_num
    constructor
    · simp; norm_num
    simp; norm_num
  -- Use the bijection to rewrite the sum
  have : ∑ᶠ m ∈ {m | ∃ x y z : ℕ, x ≤ 5 ∧ y ≤ 2 ∧ z ≤ 1 ∧ m = 2^(2*x) * 3^(1 + 2*y) * 5^(2*z) * 7 * 11 * 13}, m = ∑ᶠ t ∈ (range 6 ×ˢ range 3 ×ˢ range 2), (2^(2*t.1) * 3^(1 + 2*t.2.1) * 5^(2*t.2.2) * 7 * 11 * 13) := by 
    apply finsum_mem_eq_of_bijOn (λ m ↦ ⟨(Nat.factorization m 2)/2, (Nat.factorization m 3 - 1)/2, (Nat.factorization m 5)/2⟩)
    -- Use the bijection described earlier
    · sorry
    intro m hm
    rcases hm with ⟨x, y, z, hx, hy, hz, hm⟩
    rw [hm]
    norm_num
  rw [this, finsum_mem_finset_product₃]
  simp
  -- Rewrite the sum and use norm_num to evaluate it
  sorry
  
