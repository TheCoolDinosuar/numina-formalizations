import Mathlib

/- 3. Solve the system in integers:


$$

\left\{\begin{array}{c}
a b c d=c+199 \\
51 a^{6}+5 c^{2}+20|b+d|=2016
\end{array}\right.

$$
 -/
theorem number_theory_117566 (a b c d : ℤ) :
    a * b * c * d = c + 199 ∧ 51 * a^6 + 5 * c^2 + 20 * abs (b + d) = 2016 ↔
    (a = -1 ∧ b = 2 ∧ c = 1 ∧ d = -100) ∨ (a = -1 ∧ b = -2 ∧ c = 1 ∧ d = 100) ∨
    (a = -1 ∧ b = 100 ∧ c = 1 ∧ d = -2) ∨ (a = -1 ∧ b = -100 ∧ c = 1 ∧ d = 2) := by
  constructor
  · -- Prove that we only have these solutions
    rintro ⟨h₀, h₁⟩
    -- Rewrite the first equation
    have h₂ : c * (a * b * d - 1) = 199 := by linarith
    -- Show that 199 is prime
    have prime_199 : Prime 199 := by sorry
    -- Show that c divides 199
    have : c ∣ 199 := by apply dvd_of_mul_right_eq at h₂; tauto
    -- Find the possible values of c
    have c_sols : c = 1 ∨ c = -1 ∨ c = 199 ∨ c = -199 := by sorry
    rcases c_sols with hc | hc | hc | hc
    · -- When c = 1
      subst c
      simp at *
      have ub_a : a ≤ 1 := by
        by_contra! ha
        have : 2 ≤ a := by linarith
        have : 51 * a ^ 6 + 5 + 20 * |b + d| > 2016 := by
          calc
            51 * a ^ 6 + 5 + 20 * |b + d| ≥ 51 * 2 ^ 6 + 5 + 20 * |b + d| := by gcongr
            _ ≥ 51 * 2 ^ 6 + 5 + 20 * 0 := by gcongr; simp
            _ > 2016 := by norm_num
        linarith
      have lb_a : -1 ≤ a := by
        by_contra! ha
        have : 2 ^ 6 ≤ a ^ 6 := by sorry
        have : 51 * a ^ 6 + 5 + 20 * |b + d| > 2016 := by
          calc
            51 * a ^ 6 + 5 + 20 * |b + d| ≥ 51 * 2 ^ 6 + 5 + 20 * |b + d| := by gcongr
            _ ≥ 51 * 2 ^ 6 + 5 + 20 * 0 := by gcongr; simp
            _ > 2016 := by norm_num
        linarith
      interval_cases a
      · -- Case when a = -1
        simp at *
        have : |b + d| = 98 := by omega
        -- Prove that we get our 4 solutions
        sorry
      · -- Case when a = 0 is impossible
        linarith
      -- Case when a = 1
      simp at *
      have : |b + d| = 98 := by omega
      -- Prove that there are no solutions
      sorry
    · -- When c = -1
      subst c
      simp at *
      have ub_a : a ≤ 1 := by
        by_contra! ha
        have : 2 ≤ a := by linarith
        have : 51 * a ^ 6 + 5 + 20 * |b + d| > 2016 := by
          calc
            51 * a ^ 6 + 5 + 20 * |b + d| ≥ 51 * 2 ^ 6 + 5 + 20 * |b + d| := by gcongr
            _ ≥ 51 * 2 ^ 6 + 5 + 20 * 0 := by gcongr; simp
            _ > 2016 := by norm_num
        linarith
      have lb_a : -1 ≤ a := by
        by_contra! ha
        have : 2 ^ 6 ≤ a ^ 6 := by sorry
        have : 51 * a ^ 6 + 5 + 20 * |b + d| > 2016 := by
          calc
            51 * a ^ 6 + 5 + 20 * |b + d| ≥ 51 * 2 ^ 6 + 5 + 20 * |b + d| := by gcongr
            _ ≥ 51 * 2 ^ 6 + 5 + 20 * 0 := by gcongr; simp
            _ > 2016 := by norm_num
        linarith
      interval_cases a
      · -- Case when a = -1
        simp at *
        have : |b + d| = 98 := by omega
        -- Prove that there are no solutions
        sorry
      · -- Case when a = 0 is impossible
        linarith
      -- Case when a = 1
      simp at *
      have : |b + d| = 98 := by omega
      -- Prove that there are no solutions
      sorry
    -- Show that c is not equal to +-199
    all_goals
      subst c
      -- The LHS of h₁ will clearly be bigger than the RHS
      have : 51 * a ^ 6 + 20 * |b + d| > 2016 - (198005 : ℤ) := by
        calc
          _ ≥ 0 := by positivity
          _ > (2016 : ℤ) - 198005 := by norm_num
      linarith
  -- Prove that these solutions all work
  intro hsols
  rcases hsols with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ 
  all_goals
    subst a b c d
    constructor
    · -- Show the first equation is true
      norm_num
    -- Show the second equation is true
    norm_num
