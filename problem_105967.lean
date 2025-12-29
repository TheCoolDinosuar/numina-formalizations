import Mathlib

open BigOperators Finset Real

-- Cauchy's inequality on 3 terms
lemma l_cauchy {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) : (√(a * d) + √(b * e) + √(c * f)) ^ 2 ≤ (a + b + c) * (d + e + f) := by
  calc
    -- Split the sqrts
    _ = (√a * √d + √b * √e + √c * √f) ^ 2 := by repeat rw [← sqrt_mul (by linarith [ha, hb, hc])]
    -- Write in sum notation
    _ = (∑ i ∈ {0, 1, 2}, ![√a, √b, √c] i * ![√d, √e, √f] i) ^ 2 := by simp; rw [← add_assoc]
    -- Apply Cauchy's inequality
    _ ≤ (∑ i ∈ {0, 1, 2}, ![√a, √b, √c] i ^ 2) * ∑ i ∈ {0, 1, 2}, ![√d, √e, √f] i ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    -- Simplify sum notation
    _ = (√a ^ 2 + √b ^ 2 + √c ^ 2) * (√d ^ 2 + √e ^ 2 + √f ^ 2) := by simp; linarith
    -- Cancel the square and sqrts
    _ = (a + b + c) * (d + e + f) := by repeat rw [sq_sqrt (by linarith [ha, hb, hc, hd, he, hf])]

-- Key lemma
lemma l_key {a b c : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    ((a 0 * b 0 * c 0) ^ (1/3 : ℝ) + (a 1 * b 1 * c 1) ^ (1/3 : ℝ) + (a 2 * b 2 * c 2) ^ (1/3 : ℝ)) ^ (3 : ℝ) 
    ≤ (a 0 + a 1 + a 2) * (b 0 + b 1 + b 2) * (c 0 + c 1 + c 2) := by
  -- Define variables for our geometric means
  let G := fun i => (a i * b i * c i) ^ (1/3 : ℝ)
  -- Prove they're all positive
  have hg : ∀ i, 0 < G i := by 
    intro i 
    apply rpow_pos_of_pos
    apply mul_pos 
    apply mul_pos 
    all_goals tauto 
  conv_lhs => change (G 0 + G 1 + G 2) ^ (3 : ℝ)
  -- Apply the Cauchy lemma to two different sequences
  have : (√(a 0 * b 0) + √(a 1 * b 1) + √(a 2 * b 2)) ^ 2 ≤ (a 0 + a 1 + a 2) * (b 0 + b 1 + b 2) := l_cauchy (ha 0) (ha 1) (ha 2) (hb 0) (hb 1) (hb 2)
  have : (√(c 0 * G 0) + √(c 1 * G 1) + √(c 2 * G 2)) ^ 2 ≤ (c 0 + c 1 + c 2) * (G 0 + G 1 + G 2) := l_cauchy (hc 0) (hc 1) (hc 2) (hg 0) (hg 1) (hg 2)
  -- Set up for using the lemma again
  have : ((√(a 0 * b 0) + √(a 1 * b 1) + √(a 2 * b 2)) ^ 2) * ((√(c 0 * G 0) + √(c 1 * G 1) + √(c 2 * G 2)) ^ 2) ≥ (G 0 + G 1 + G 2) ^ 4 := by
    calc
      _ = _ := by rw [← mul_pow]
      -- Use the result
      _ ≥ ((√(√(a 0 * b 0) * √(c 0 * G 0)) +
           √(√(a 1 * b 1) * √(c 1 * G 1)) +
           √(√(a 2 * b 2) * √(c 2 * G 2))) ^ 2) ^ 2 := by 
       rw [ge_iff_le, sq_le_sq₀ (by positivity) (by positivity)]
       exact l_cauchy (show 0 < √(a 0 * b 0) by rw [sqrt_pos]; nlinarith [ha 0, hb 0])
                      (show 0 < √(a 1 * b 1) by rw [sqrt_pos]; nlinarith [ha 1, hb 1])
                      (show 0 < √(a 2 * b 2) by rw [sqrt_pos]; nlinarith [ha 2, hb 2])
                      (show 0 < √(c 0 * G 0) by rw [sqrt_pos]; nlinarith [hc 0, hg 0])
                      (show 0 < √(c 1 * G 1) by rw [sqrt_pos]; nlinarith [hc 1, hg 1])
                      (show 0 < √(c 2 * G 2) by rw [sqrt_pos]; nlinarith [hc 2, hg 2])
      _ = _ := by 
        -- Combine sqrts
        rw [← sqrt_mul (by nlinarith [ha 0, ha 1, ha 2, hb 0, hb 1, hb 2])]
        rw [← sqrt_mul (by nlinarith [ha 0, ha 1, ha 2, hb 0, hb 1, hb 2])]
        rw [← sqrt_mul (by nlinarith [ha 0, ha 1, ha 2, hb 0, hb 1, hb 2])]
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
        -- Rewrite in terms of G
        rw [show a 0 * b 0 * c 0 = G 0 ^ (3 : ℝ) by rw [← rpow_mul (by apply mul_nonneg; apply mul_nonneg; all_goals apply le_of_lt; tauto)]; norm_num]
        rw [show a 1 * b 1 * c 1 = G 1 ^ (3 : ℝ) by rw [← rpow_mul (by apply mul_nonneg; apply mul_nonneg; all_goals apply le_of_lt; tauto)]; norm_num]
        rw [show a 2 * b 2 * c 2 = G 2 ^ (3 : ℝ) by rw [← rpow_mul (by apply mul_nonneg; apply mul_nonneg; all_goals apply le_of_lt; tauto)]; norm_num]
        repeat rw [← rpow_add_one (by linarith [hg 0, hg 1, hg 2])]
        norm_num
        rw [show (4 : ℝ) = 2 * 2 by norm_num]
        repeat rw [rpow_mul (by linarith [hg 0, hg 1, hg 2])]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by simp]
        repeat rw [rpow_natCast]
        repeat
          rw [sqrt_sq (by positivity)]
          rw [sqrt_sq (by linarith [hg 0, hg 1, hg 2])]
        rw [← pow_mul]
  rw [← mul_le_mul_right (show 0 < G 0 + G 1 + G 2 by linarith [hg 0, hg 1, hg 2])]
  -- The LHS of the previous result is an intermediary bound
  trans ((√(a 0 * b 0) + √(a 1 * b 1) + √(a 2 * b 2)) ^ 2) * ((√(c 0 * G 0) + √(c 1 * G 1) + √(c 2 * G 2)) ^ 2)
  · -- Use previous result
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by simp, rpow_natCast, ← pow_succ (G 0 + G 1 + G 2) 3]
    tauto
  · calc
      -- Use the other two results
      _ ≤ ((a 0 + a 1 + a 2) * (b 0 + b 1 + b 2)) * ((c 0 + c 1 + c 2) * (G 0 + G 1 + G 2)) := by gcongr; nlinarith [ha 0, ha 1, ha 2, hb 0, hb 1, hb 2]
      _ = _ := by ring
  
lemma l_ineq_1 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a ^ 2 / (1 + Real.sqrt (b * c)) + b ^ 2 / (1 + Real.sqrt (c * a)) + c ^ 2 / (1 + Real.sqrt (a * b)) ≥ (a + b + c) ^ 2 / (3 + √(a * b) + √(b * c) + √(c * a)) := by
  rw [ge_iff_le]
  -- Define our vectors to use Titu's lemma
  let f := ![a, b, c]
  let g := ![1 + √(b * c), 1 + √(c * a), 1 + √(a * b)]
  -- Rewrite into sum form
  suffices (∑ i ∈ {0, 1, 2}, f i) ^ 2 / ∑ i ∈ {0, 1, 2}, g i ≤ ∑ i ∈ {0, 1, 2}, (f i) ^ 2 / g i by
    conv at this =>
      unfold f g
      simp
      congr
      · congr
        · rw [← add_assoc] 
        · equals 3 + √(a * b) + √(b * c) + √(c * a) => ring
      · rw [← add_assoc]
    tauto
  -- Apply Titu's lemma
  apply sq_sum_div_le_sum_sq_div
  -- Check positivity conditions
  unfold g
  intro i hi
  aesop <;> positivity

-- Start to bound a + b + c by using AM-GM
lemma l_ineq_2 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c): 
    2 * (a + b + c) ≥ 3 * ((a + b) * (b + c) * (c + a)) ^ (1/3 : ℝ) := by
  have : (a + b) ^ (1/3 : ℝ) * (b + c) ^ (1/3 : ℝ) * (c + a) ^ (1/3 : ℝ) ≤ ( (1/3) * (a + b) + (1/3) * (b + c) + (1/3) * (c + a) ) := by
    -- Apply AM-GM
    apply Real.geom_mean_le_arith_mean3_weighted
    -- Verify conditions
    all_goals
      try positivity
    norm_num
  conv at this =>
    congr
    · -- Rewrite the LHS
      repeat rw [← mul_rpow (by positivity) (by positivity)]
    · -- Rewrite the RHS
      equals 1 / 3 * (2 * (a + b + c)) => linarith
  -- We get our result
  linarith

-- Rewrite √(a * b) as a cube root, which will be useful in applying l_key
lemma l_key2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : √(a * b) = (a * b * √(a * b)) ^ (1/3 : ℝ) := by
  -- Convert sqrt into rpow
  rw [sqrt_eq_rpow, mul_rpow (by positivity) (by positivity)]
  -- Combine into whole powers
  conv_rhs =>
    lhs
    equals (a ^ (1/2 : ℝ) * a) * (b ^ (1/2 : ℝ) * b) => ring
  repeat rw [← rpow_add_one (by positivity)]
  norm_num
  rw [mul_rpow (by positivity) (by positivity)]
  repeat rw [← rpow_mul (by positivity)]
  norm_num

-- Use AM-GM to further bound a the results of l_key
lemma l_amgm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a + b + √(a * b) ≤ 3 / 2 * (a + b) := by
  have : √(a * b) ≤ 1 / 2 * (a + b) := by
    rw [sqrt_eq_rpow, mul_add, mul_rpow (by positivity) (by positivity)]
    apply geom_mean_le_arith_mean2_weighted <;> try {positivity}
    -- Check condition
    norm_num
  linarith

/- 5. Let $a, b, c$ be positive real numbers, and satisfy $(a+b)(b+c)(c+a)=1$.

Prove: $\frac{a^{2}}{1+\sqrt{b c}}+\frac{b^{2}}{1+\sqrt{c a}}+\frac{c^{2}}{1+\sqrt{a b}} \geqslant \frac{1}{2}$. -/
theorem inequalities_105967
    (a b c : ℝ)
    (ha : 0 < a)
    (hb : 0 < b)
    (hc : 0 < c)
    (h : (a + b) * (b + c) * (c + a) = 1) :
    1 / 2 ≤ a ^ 2 / (1 + Real.sqrt (b * c)) + b ^ 2 / (1 + Real.sqrt (c * a)) +
    c ^ 2 / (1 + Real.sqrt (a * b)) := by
  -- Bound a + b + c
  have habc : a + b + c ≥ 3 / 2 := by
    -- Use l_ineq_2
    have : _ := l_ineq_2 ha hb hc
    -- Use the condition h
    rw [h, one_rpow] at this
    linarith
  -- Get a bound on √(a * b) + √(b * c) + √(c * a) using the key lemma and AM-GM
  have habc' : √(a * b) + √(b * c) + √(c * a) ≤ 3 / 2 := by 
    -- Cube both sides
    rw [← rpow_le_rpow_iff (by positivity) (by norm_num) (show 0 < 3 by norm_num)]
    -- Use l_key2 to set up using l_key
    rw [l_key2 ha hb, l_key2 hb hc, l_key2 hc ha]
    -- Define vectors to use l_key on
    let x := ![√(a * b), b, a]
    let y := ![b, √(b * c), c]
    let z := ![a, c, √(c * a)]
    --#help tactic interval_cases
    have hx : ∀ i, 0 < x i := by intro i; fin_cases i <;> aesop
    have hy : ∀ i, 0 < y i := by intro i; fin_cases i <;> aesop
    have hz : ∀ i, 0 < z i := by intro i; fin_cases i <;> aesop
    calc
      _ = ((x 0 * y 0 * z 0) ^ (1 / 3 : ℝ) + (x 1 * y 1 * z 1) ^ (1 / 3 : ℝ) + (x 2 * y 2 * z 2) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by unfold x y z; simp; ring
      -- Apply l_key
      _ ≤ _ := l_key hx hy hz
      -- Apply l_amgm
      _ ≤ (3 / 2 * (a + b)) * (3 / 2 * (b + c)) * (3 / 2 * (c + a)) := by
        gcongr 
        all_goals 
          -- Unfold x y z and simplify
          try unfold x
          try unfold y 
          try unfold z
          simp
          -- Clear nonnegativitiy goals
          try positivity
        · linarith [l_amgm ha hb]
        · linarith [l_amgm hb hc]
        · linarith [l_amgm hc ha]
      -- Combine some terms
      _ = (3 / 2) ^ 3 * ((a + b) * (b + c) * (c + a)) := by ring
      _ = _ := by 
        -- Use the condition again
        rw [h, mul_one] 
        -- Convert exponent to real number
        nth_rw 3 [show (3 : ℝ) = ((3 : ℕ) : ℝ) by simp] 
        symm
        apply rpow_natCast
  rw [← ge_iff_le]
  -- Final calculation
  calc
    -- Use ineq_1
    _ ≥ (a + b + c) ^ 2 / (3 + √(a * b) + √(b * c) + √(c * a)) := l_ineq_1 ha hb hc
    -- Use ineq_3
    _ ≥ (3 / 2) ^ 2 / (3 + √(a * b) + √(b * c) + √(c * a)) := by rw [ge_iff_le, div_le_div_iff_of_pos_right (by positivity)]; nlinarith
    -- Use ineq_4
    _ ≥ (3 / 2) ^ 2 / (3 + 3 / 2) := by rw [ge_iff_le, div_le_div_iff_of_pos_left (by positivity) (by positivity) (by positivity)]; linarith
    _ = 1 / 2 := by norm_num
