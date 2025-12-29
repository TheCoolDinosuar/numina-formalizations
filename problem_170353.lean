import Mathlib

-- SOS Identity
lemma l_key {a b c : ℝ} {S_a S_b S_c : ℝ → ℝ → ℝ → ℝ} (habc : a ≥ b ∧ b ≥ c) (hSb : ∀ a b c, a ≥ b ∧ b ≥ c ∧ 0 < a ∧ 0 < b ∧ 0 < c → S_b a b c ≥ 0) (hSc : ∀ a b c, a ≥ b ∧ b ≥ c ∧ 0 < a ∧ 0 < b ∧ 0 < c → S_c a b c ≥ 0) (h : ∀ a b c, a ≥ b ∧ b ≥ c ∧ 0 < a ∧ 0 < b ∧ 0 < c → b ^ 2 * (S_a a b c) + a ^ 2 * (S_b a b c) ≥ 0) :
    a ≥ b ∧ b ≥ c ∧ 0 < a ∧ 0 < b ∧ 0 < c → (S_a a b c) * (b - c) ^ 2 + (S_b a b c) * (c - a) ^ 2 + (S_c a b c) * (a - b) ^ 2 ≥ 0 := by
  rintro ⟨h₀, h₁, ha, hb, hc⟩
  have key : (a - c) ^ 2 ≥ a ^ 2 / b ^ 2 * (b - c) ^ 2 := by
    -- Rewrite and square root
    rw [← div_pow, ← mul_pow, ge_iff_le, sq_le_sq₀ (by apply mul_nonneg; apply div_nonneg <;> positivity; linarith) (by linarith)]
    -- Clear denominators
    field_simp
    rw [← mul_le_mul_right hb, div_mul_cancel₀ _ (by positivity)]
    nlinarith
  calc
    -- Delete the S_c term
    _ ≥ (S_a a b c) * (b - c) ^ 2 + (S_b a b c) * (c - a) ^ 2 + 0 := by nlinarith [hSc a b c ⟨h₀, h₁, ha, hb, hc⟩]
    -- Use the key
    _ ≥ (S_a a b c) * (b - c) ^ 2 + (S_b a b c) * (a ^ 2 / b ^ 2 * (b - c) ^ 2) := by nlinarith [hSb a b c ⟨h₀, h₁, ha, hb, hc⟩]
    _ = ((b - c) / b) ^ 2 * (b ^ 2 * (S_a a b c) + a ^ 2 * (S_b a b c)) := by
      rw [div_pow, mul_add, ← mul_assoc (_ / _), div_mul_cancel₀ _ (by positivity)]
      ring
    -- Follows from the conditions
    _ ≥ 0 := by nlinarith [h a b c ⟨h₀, h₁, ha, hb, hc⟩]

-- Three numbers are ordered in 1 of six ways
lemma l_ordering (a b c : ℝ) :
    a ≥ b ∧ b ≥ c ∨ a ≥ c ∧ c ≥ b 
    ∨ b ≥ c ∧ c ≥ a ∨ b ≥ a ∧ a ≥ c 
    ∨ c ≥ b ∧ b ≥ a ∨ c ≥ a ∧ a ≥ b := by
  by_cases h1 : a ≥ b
  · -- If a ≥ b, then we need to consider the relation between b and c
    by_cases h2 : b ≥ c
    · -- If a ≥ b and b ≥ c, then a ≥ b ∧ b ≥ c is true
      left
      constructor <;> linarith
    · -- If a ≥ b and ¬(b ≥ c), so c > b
      by_cases h3 : a ≥ c
      · -- If a ≥ c and c > b, then a ≥ c ∧ c ≥ b is true
        right
        left
        constructor <;> linarith
      · -- If a ≥ b, c > b, and ¬(a ≥ c), so c > a
        have h4 : c ≥ a := by linarith
        have h6 : a ≥ b := by linarith
        have h7 : c ≥ a ∧ a ≥ b := ⟨h4, h6⟩
        tauto
  · -- If ¬(a ≥ b), so b > a
    by_cases h2 : b ≥ c
    · -- If b > a and b ≥ c
      by_cases h3 : a ≥ c
      · -- If b > a, b ≥ c, and a ≥ c
        have h4 : a ≥ c := by linarith
        have h6 : b ≥ a := by linarith
        have h7 : b ≥ a ∧ a ≥ c := ⟨h6, h4⟩
        tauto
      · -- If b > a, b ≥ c, and ¬(a ≥ c), so c > a
        have h5 : b ≥ c := by linarith
        have h7 : b ≥ c ∧ c ≥ a := ⟨h5, by linarith⟩
        tauto
    · -- If b > a and ¬(b ≥ c), so c > b
      by_cases h3 : a ≥ c
      · -- If b > a, c > b, and a ≥ c
        linarith
      · -- If b > a, c > b, and ¬(a ≥ c), so c > a
        have h7 : c ≥ b ∧ b ≥ a := ⟨by linarith, by linarith⟩
        tauto

/- 3. Given $a, b, c \in \mathbf{R}_{+}$. Prove:

$$

\sum \frac{b+c-2 a}{a^{2}+b c} \geqslant 0 .

$$
 -/
theorem inequalities_170353 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (b + c - 2 * a) / (a^2 + b * c) + (c + a - 2 * b) / (b^2 + a * c) +
    (a + b - 2 * c) / (c^2 + a * b) ≥ 0 := by
  -- Combine fractions
  field_simp
  -- Remove the fraction
  apply div_nonneg
  -- Clear the condition first
  swap
  · positivity
  · -- Assume WLOG that a ≥ b ≥ c
    wlog h : a ≥ b ∧ b ≥ c generalizing a b c
    · -- Prove that this is okay by symmetry
      have : a ≥ c ∧ c ≥ b ∨ b ≥ c ∧ c ≥ a ∨ b ≥ a ∧ a ≥ c ∨ c ≥ b ∧ b ≥ a ∨ c ≥ a ∧ a ≥ b := by 
        have : _ := l_ordering a b c
        tauto
      -- Clear every case
      rcases this with h | h | h | h | h
      · specialize this a c b ha hc hb h
        linarith
      · specialize this b c a hb hc ha h
        linarith
      · specialize this b a c hb ha hc h
        linarith
      · specialize this c b a hc hb ha h
        linarith
      · specialize this c a b hc ha hb h
        linarith
    -- Rewrite the inequality into a sum of squares form
    suffices (a ^ 2 + b * c) * (b + c - a) * (b - c) ^ 2 + (b ^ 2 + c * a) * (c + a - b) * (c - a) ^ 2 + (c ^ 2 + a * b) * (a + b - c) * (a - b) ^ 2 ≥ 0 by nlinarith
    -- Apply the key lemma
    apply l_key h
    -- Check conditions
    · rintro a b c ⟨h₀, h₁, ha, hb, hc⟩
      apply mul_nonneg
      · positivity
      · linarith
    · rintro a b c ⟨h₀, h₁, ha, hb, hc⟩
      apply mul_nonneg
      · positivity
      · linarith
    -- Show that the main condition in key lemma is satisfied
    · rintro a b c ⟨h₀, h₁, ha, hb, hc⟩
      -- Expand the inequality
      suffices a^2 * b^2 * c + b^4 * c + b^3 * c^2 - a * b^3 * c + a^2 * b^2 * c + a^3 * c^2 + a^4 * c - a^3 * b * c ≥ 0 by linarith
      -- Bound the negative terms directly
      have : a^2 * b^2 * c ≥ a * b^3 * c := by
        conv =>
          congr
          · equals (a * b^2 * c) * a => ring
          · equals (a * b^2 * c) * b => ring
        rw [ge_iff_le, mul_le_mul_left (by positivity)]
        linarith
      have : a^4 * c ≥ a^3 * b * c := by
        conv =>
          congr
          · equals (a^3 * c) * a => ring
          · equals (a^3 * c) * b => ring
        rw [ge_iff_le, mul_le_mul_left (by positivity)]
        linarith
      calc
        _ ≥ b^4 * c + b^3 * c^2 + a^2 * b^2 * c + a^3 * c^2 := by linarith
        _ ≥ 0 := by positivity
    · -- Remaining conditions
      tauto
