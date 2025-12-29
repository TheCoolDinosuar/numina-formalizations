import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic

open Set

def isGood (n : ℕ) := ∃ x y z, x > 0 ∧ y > 0 ∧ z > 0 ∧ x^3 + y^3 = z^n

-- Characterization of good numbers
lemma isGood_iff_not_dvd_three : ∀ n, isGood n ↔ ¬ 3 ∣ n := by
  have isGood_propagate (n : ℕ) : isGood n → isGood (n + 3) := by
    intro hn
    rcases hn with ⟨x, y, z, hx, hy, hz, h⟩
    use (x*z)
    use (y*z)
    use z
    refine ⟨by positivity, by positivity, by positivity, ?_⟩
    -- Factor out a z^3
    rw [mul_pow, mul_pow, pow_add, ← add_mul, mul_left_inj' (by positivity)]
    exact h
  -- Multiples of three are not good
  have mul_three_not_isGood (n : ℕ) : 3 ∣ n → ¬ isGood n := by
    intro hn
    intro n_good
    rcases hn with ⟨m, hm⟩
    rcases n_good with ⟨x, y, z, hx, hy, hz, h⟩
    rw [hm, mul_comm, pow_mul] at h
    -- Use Fermat's Last Theorem to show that exponent of 3 can't work
    exact fermatLastTheoremThree x y (z^m) (by positivity) (by positivity) (by positivity) h
  -- Nonmultiples of three are good
  have not_mul_three_isGood (n : ℕ) : ¬ 3 ∣ n → isGood n := by
    intro hn
    have n_residue : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases n_residue with res_one | res_two
    · sorry
    sorry
  intro n
  tauto



/- 8. If a positive integer $n$ makes the equation $x^{3}+y^{3}=z^{n}$ have positive integer solutions $(x, y, z)$, then $n$ is called a "good number". Then, the number of good numbers not exceeding 2,019 is $\qquad$ . -/
theorem number_theory_260669 :
    (Finset.range 2020).filter isGood  = 1346 := by
  -- If n is good, then n + 3 is good.
  -- Work directly on the set now
  let S := {n | n ≤ 2019 ∧ isGood n}
  rw [ncard_eq_toFinset_card S]
