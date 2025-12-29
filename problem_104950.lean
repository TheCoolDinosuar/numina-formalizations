import Mathlib

open Finset Nat Real

/- 1. Let $x_{1}, x_{2}, \cdots, x_{n}$ all be positive numbers, prove that: $\frac{x_{1}^{2}}{x_{2}}+\frac{x_{2}^{2}}{x_{3}}+\cdots+\frac{x_{n-1}^{2}}{x_{n}}+\frac{x_{n}^{2}}{x_{1}} \geqslant$ $x_{1}+x_{2}+\cdots+x_{n}$. -/
theorem inequalities_104950 {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) (hx : ∀ i ∈ range n, 0 < x i) : ∑ i ∈ range n, (x i)^2 / x ((i + 1) % n) ≥ ∑ i ∈ range n, x i := by 
  -- Use AM-GM inequality to get a bound for each term
  have ineq (k : ℕ) : k < n → (x k)^2 / x ((k + 1) % n) + x ((k + 1) % n) ≥ 2 * x k := by
    let a := x k; let b := x ((k + 1) % n)
    change k < n → a^2 / b + b ≥ 2*a
    intro hk
    -- a is positive
    have a_pos : 0 < x k := by
      apply hx
      simp [hk]
    -- b is positive
    have b_pos : 0 < x ((k + 1) % n) := by
      apply hx
      simp
      apply mod_lt
      linarith
    have amgm : (a^2/b)^(1/2 : ℝ) * b^(1/2 : ℝ) ≤ (1/2)*(a^2/b) + (1/2)*b := by
      -- Apply the AM-GM inquality
      apply geom_mean_le_arith_mean2_weighted
      -- Check that 1/2 is positive
      · positivity
      -- Check that 1/2 is positive
      · positivity
      · unfold a b
        apply div_nonneg
        · apply sq_nonneg
        linarith
      -- Check b is positive
      · unfold b
        linarith
      -- Check 1/2 + 1/2 = 1
      norm_num
    -- Simplify geometric product
    have : (a^2/b)^(1/2 : ℝ) * b^(1/2 : ℝ) = a := by
      rw [← rpow_natCast, ← mul_rpow, div_mul_cancel₀, ← rpow_mul]
      · simp
      -- Check all the conditions we needed for rewrites
      · linarith
      · positivity
      · positivity
      positivity
    rw [this] at amgm
    linarith
  -- Show that cyclic shifting the sum keeps it invariant
  have cyclic_shift : ∑ i ∈ range n, x i = ∑ i ∈ range n, x ((i + 1) % n) := by
    apply Finset.sum_bij (fun (i : ℕ) _ => if i = 0 then n - 1 else i - 1)
    -- Show (a + 1) % n ∈ range n
    · intro a ha
      rw [mem_range]
      cases a with
      | zero => simp; exact hn
      | succ a => simp; rw [mem_range] at ha; linarith
    -- Show injectivity
    · intro a ha b hb hab
      simp at ha; simp at hb
      -- Have to do 4 cases on values of a and b
      cases a with
      | zero =>
        cases b with 
        | zero => rfl
        | succ b =>
          simp at hab
          have : 1 ≤ n := by linarith
          rw [← hab] at hb
          simp [this] at hb
      | succ a =>
        cases b with 
        | zero => 
          simp at hab
          rw [hab] at ha
          have : 1 ≤ n := by linarith
          simp [this] at ha
        | succ b => 
          simp at hab
          linarith
    -- Show surjectivity
    · intro a ha
      have a_val : a = n - 1 ∨ a < n - 1 := by 
        rw [mem_range] at ha
        have : a ≤ n - 1 := le_pred_of_lt ha
        exact eq_or_lt_of_le this
      -- Do casework on zero, or successor
      cases a_val with
      | inl h => 
        use 0
        have : 0 ∈ range n := by rw [mem_range]; exact hn
        use this
        simp
        exact symm h
      | inr h => 
        use a + 1
        have : a + 1 ∈ range n := by
          rw [mem_range]
          calc
            a + 1 < (n - 1) + 1 := by linarith
            _ = n := by rw [Nat.sub_add_cancel (show 1 ≤ n by linarith)]
        use this
        simp
    -- Prove that our bijection works
    · intro a ha
      have a_val : a = n - 1 ∨ a < n - 1 := by 
        rw [mem_range] at ha
        have : a ≤ n - 1 := le_pred_of_lt ha
        exact eq_or_lt_of_le this
      cases a_val with
      | inl h => 
        rw [h]
        -- Do casework on whether or not n - 1 = 0
        sorry
      | inr h => 
        cases a with
        | zero => simp [(show 1 ≤ n by linarith)]
        | succ a => 
          simp
          have : a + 1 < n := by rw [mem_range] at ha; exact ha
          rw [mod_eq_of_lt this]
  -- Sum the bound over all i
  have summed_ineq : ∑ i ∈ range n, (x i)^2 / x ((i + 1) % n) + ∑ i ∈ range n, x i ≥ 2 * (∑ i ∈ range n, x i) := by 
    nth_rw 1 [cyclic_shift]
    have : ∀ i < n, 0 < x i := by
      intro i hi
      rw [← Finset.mem_range] at hi
      exact hx i hi
    rw [ge_iff_le, mul_sum, ← sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← ge_iff_le]
    exact ineq i hi
  linarith
