import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Defs
import Mathlib.Tactic.Common

open Real

-- We need to define an external recursive function which will be used later in the proof
def b' : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 4
  | 3 => 24
  | n + 4 => 2 * (b' (n + 3)) * ((b' (n + 2))^2 + 1)

-- We show that b' is positive
lemma b'_pos (n : ℕ) : 2 ≤ n → b' n > 0 := by
  intro h
  -- Casework on n = 2, n = 3, and n + 4
  have n_cases : n = 2 ∨ 3 ≤ n := by
    rw [← ge_iff_le, show n ≥ 2 ↔ 2 = n ∨ n > 2 by rw [ge_iff_le, gt_iff_lt]; exact le_iff_eq_or_lt] at h
    rcases h with h | h
    · left; tauto
    right; exact h
  rcases n_cases with n_eq_two | three_le_n
  · rw [n_eq_two, b']; positivity
  induction n, three_le_n using Nat.le_induction with
  | base => rw [b']; positivity
  | succ n h ih => 
    unfold b'
    -- Rewrite n + 1 to match b' definition
    rw [show n + 1 = (n - 3) + 4 by simp; rw [Nat.sub_add_cancel (by linarith)]]
    simp
    rw [Nat.sub_add_cancel (by linarith), ← gt_iff_lt]
    exact ih (by linarith)

-- Custom induction scheme: To prove P for all 2 ≤ n, it suffices to prove for n = 2 and n = 3, and then proceed with twoStepInduction
lemma induction {P : ∀ n, 2 ≤ n → Prop} (two : P 2 (le_refl 2)) (three : P 3 (by norm_num))
    (more : ∀ n h2n, P n h2n → P (n + 1) (by linarith) → P (n + 2) (by linarith)) : ∀ n h2n, P n h2n := by sorry

/- Example 8 The sequence $\left\{a_{n}\right\}$ is defined by the following rule: $a_{1}=1, a_{n+1}=\frac{1}{2} a_{n}+\frac{1}{4 a_{n}}$, prove: for $n>$ $1, \sqrt{\frac{2}{2 a_{n}^{2}-1}}$ is always a positive integer. -/
theorem algebra_153347 {a : ℕ → ℝ} (ha1 : a 1 = 1)
    (han : ∀ n, a (n + 1) = (1 / 2) * a n + (1 / (4 * a n))) :
    ∀ n > 1, ∃ m : ℕ, m > 0 ∧ sqrt ((2 / (2 * (a n)^2 - 1)) : ℝ) = m := by
  -- Small values of a
  have a_two : a 2 = 3 / 4 := by
    have : _ := han 1
    rw [ha1] at this
    norm_num at this
    tauto
  have a_three : a 3 = 17 / 24 := by
    have : _ := han 2
    rw [a_two] at this
    norm_num at this
    tauto
  let b := fun n => sqrt (2 / (2 * (a n)^2 - 1))
  -- Show that denominator is nonzero for n > 1
  have nonzero : ∀ n > 1, 2 * a n ^ 2 - 1 > 0 := by
    intro n hn
    -- Fill on the sorry by proving the equivalence
    rw [show n > 1 ↔ 2 ≤ n by sorry] at hn
    induction n, hn using Nat.le_induction with
    | base => rw [a_two]; positivity
    | succ k hk ih => 
      rw [gt_iff_lt]
      apply sub_pos_of_lt
      -- Fill in the sorry by showing a (k + 1) ^ 2 is positivie
      rw [← div_lt_iff₀ (by sorry), one_div_lt (by sorry) (by positivity), han, add_sq, mul_pow, div_pow, div_pow, mul_pow, ← mul_assoc 2]
      -- Fill in the sorry by simplifying the right hand side and using the AM-GM inequality
      sorry
  -- Prove that b is nonzero
  have nonzero_b : ∀ n > 1, b n ≠ 0 := by
    intro n hn
    unfold b
    intro h
    rw [sqrt_eq_zero (div_nonneg (by positivity) (by linarith [nonzero n hn])), div_eq_zero_iff] at h
    have : _ := nonzero n hn
    rcases h <;> linarith
  -- Recurrence relation for b^2
  have b_sq_recurrence : ∀ n > 1, (b (n + 1))^2 = 4 * (b n)^2 * ((b (n - 1))^2 + 1)^2 := by
    -- Write a n ^ 2 in terms of b n ^ 2
    have a_of_b (n : ℕ) : n > 1 → a n ^ 2 = 1 / (b n ^ 2) + 1 / 2 := by
      intro hn
      have : b n = √(2 / (2 * a n ^ 2 - 1)) := by dsimp
      rw [← sq_eq_sq₀ (by positivity) (by positivity)] at this
      nth_rw 2 [sq_sqrt (div_nonneg (by positivity) (by linarith [nonzero n hn]))] at this
      symm at this
      rw [div_eq_iff (by linarith [nonzero n hn])] at this
      field_simp; symm
      rw [← eq_sub_iff_add_eq, div_eq_iff (by nlinarith [nonzero_b n hn]), mul_comm, mul_comm _ 2]
      tauto
    -- Write a (n + 1) ^ 2 in terms of a n ^ 2
    have a_sq (n : ℕ) : a (n + 1) ^ 2 = 1 / 4 * a n ^ 2 + 1 / (16 * a n ^ 2) + 1 / 4 := by
      rw [han n, add_sq, mul_pow, div_pow, div_pow, mul_pow]
      -- Finish the computation
      sorry
    intro n hn
    have : _ := a_sq n
    rw [a_of_b (n + 1) (by linarith), a_of_b n hn] at this
    -- Finish simplification
    sorry
  -- Square root the recurrence
  have b_recurrence : ∀ n > 1, b (n + 1) = 2 * (b n) * ((b (n - 1))^2 + 1) := by
    intro n hn
    have : _ := b_sq_recurrence n hn
    rw [show 4 * b n ^ 2 * (b (n - 1) ^ 2 + 1) ^ 2 = (2 * b n * (b (n - 1) ^ 2 + 1)) ^ 2 by sorry] at this
    rw [sq_eq_sq₀ (by positivity) (by positivity)] at this
    tauto
  -- Small values of b
  have b_two : b 2 = 4 := by 
    unfold b
    rw [a_two]
    norm_num
    rw [sqrt_eq_cases]
    left
    norm_num
  have b_three : b 3 = 24 := by 
    unfold b
    rw [a_three]
    norm_num
    rw [sqrt_eq_cases]
    left
    norm_num
  -- It's enough to show that b n = b' n
  suffices ∀ n ≥ 2, b n = b' n by
    intro n hn
    use b' n
    refine ⟨b'_pos n (by linarith), ?_⟩
    exact this n (by linarith)
  -- Now we prove equality holds
  intro n hn
  -- We use our custom induction scheme to conclude
  induction n, hn using induction with
  | two => rw [b_two, b']; simp
  | three => rw [b_three, b']; simp
  | more m hm ih ih'=>
    rw [b_recurrence (m + 1) (by linarith), show m + 2 = (m - 2) + 4 by sorry, b']
    rw [show m - 2 + 3 = m + 1 by simp; exact Nat.sub_add_cancel hm, show m - 2 + 2 = m by rw [Nat.sub_add_cancel hm]]
    simp
    rw [ih, ih']
