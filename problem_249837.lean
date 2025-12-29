import Mathlib

-- We use a case of the rearrangement inequality 
lemma l_key1 {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 ≤ x ^ 3 + y ^ 3 + z ^ 3 - (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x) := by
  -- Use cyclic sums of the same inequality
  have h1 : x ^ 3 + x ^ 3 + y ^ 3 ≥ 3 * x ^ 2 * y := by
    nlinarith [sq_nonneg (x - y)]
  have h2 : y ^ 3 + y ^ 3 + z ^ 3 ≥ 3 * y ^ 2 * z := by
    nlinarith [sq_nonneg (y - z)]
  have h3 : z ^ 3 + z ^ 3 + x ^ 3 ≥ 3 * z ^ 2 * x := by
    nlinarith [sq_nonneg (z - x)]
  linarith

-- Weaker version of AM-GM that we will use
lemma l_key2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a ^ 2 - a * b + b ^ 2 := by
  calc
    -- Trivial inequality
    0 ≤ (a - b) ^ 2 := by nlinarith
    _ = (a ^ 2 - 2 * a * b + b ^ 2) + 0 := by nlinarith
    -- Add a * b to the RHS since a * b is positive
    _ ≤ (a ^ 2 - 2 * a * b + b ^ 2) + a * b := by gcongr; positivity
    _ = _ := by linarith

-- One of x, y, z is always smaller than the other two
lemma l_cases {x y z : ℝ} :
    (z ≤ y ∧ z ≤ x) ∨ (x ≤ z ∧ x ≤ y) ∨ (y ≤ x ∧ y ≤ z) := by
  -- Either x or y is smaller
  have h1 : x ≤ y ∨ y ≤ x := by
    apply le_total
  -- Casework on whether x or y is smaller
  cases h1 with
  -- x is smaller
  | inl h1 =>
    -- Either x or z is smaller
    have h2 : x ≤ z ∨ z ≤ x := by
      apply le_total
    -- Casework on whether x or z is smaller
    cases h2 with
    -- x is smaller
    | inl h2 =>
      right
      left
      constructor
      · linarith
      · linarith
    -- z is smaller
    | inr h2 =>
      left
      constructor
      · linarith
      · linarith
  -- y is smaller
  | inr h1 =>
    -- Either y or z is smaller
    have h2 : y ≤ z ∨ z ≤ y := by
      apply le_total
    -- Caseowork on whether y or z is smaller
    cases h2 with
    -- y is smaller
    | inl h2 =>
      right
      right
      constructor
      · linarith
      · linarith
    -- z is smaller
    | inr h2 =>
      left
      constructor
      · linarith
      · linarith

/- ## Task 1.

Given a real number $\alpha \geqslant \frac{1}{2}$. Prove that for positive real numbers $x, y, z$ the following inequality holds:


$$

x(x-y)(\alpha x-y)+y(y-z)(\alpha y-z)+z(z-x)(\alpha z-x) \geqslant 0

$$
 -/
theorem inequalities_249837 (α : ℝ) (hα : α ≥ 1 / 2) (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x * (x - y) * (α * x - y) + y * (y - z) * (α * y - z) + z * (z - x) * (α * z - x) ≥ 0 := by 
  -- Rewrite the inequality
  suffices α * (x ^ 3 + y ^ 3 + z ^ 3 - (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x)) ≥ x ^ 2 * y + y ^ 2 * z + z ^ 2 * x - x * y ^ 2 - y * z ^ 2 - z * x ^ 2 by linarith
  -- We only need to prove when α = 1 / 2
  trans 1 / 2 * (x ^ 3 + y ^ 3 + z ^ 3 - (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x))
  · -- By the lemma, the second factor is positive
    gcongr
    exact l_key1 hx hy hz
  -- Simplify to cyclic form
  suffices x ^ 3 + y ^ 3 + z ^ 3 + 2 * (x * y ^ 2 + y * z ^ 2 + z * x ^ 2) ≥ 3 * (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x) by linarith
  -- WLOG we assume that z is the minimum of y and z
  wlog h : z ≤ y ∧ z ≤ x generalizing x y z
  · have l_cases := @l_cases x y z
    -- Now we do casework on which is the minimum
    cases l_cases with
    | inl hz' => exact this x y z hx hy hz hz'
    | inr l_cases =>
      cases l_cases with
      | inl hx' => linarith [this y z x hy hz hx hx']
      | inr hy' => linarith [this z x y hz hx hy hy']
  let a := x - z
  let b := y - z
  have ha : a ≥ 0 := by unfold a; linarith
  have hb : b ≥ 0 := by unfold b; linarith
  -- Expand the inequality
  suffices a ^ 3 - 3 * a ^ 2 * b + 2 * a * b ^ 2 + b ^ 3 + 2 * z * (a ^ 2 - a * b + b ^ 2) ≥ 0 by
    rw [show x = z + a by unfold a; linarith, show y = z + b by unfold b; linarith]
    linarith
  -- Bound the LHS using l_key2, and then write the remaining terms as a sum of squares
  calc 
    _ ≥ a ^ 3 - 3 * a ^ 2 * b + 2 * a * b ^ 2 + b ^ 3 + 2 * z * 0 := by gcongr; exact l_key2 ha hb
    _ = a * (a - 2 * b) ^ 2 + b * (a - b) ^ 2 := by linarith
    _ ≥ 0 := by positivity
