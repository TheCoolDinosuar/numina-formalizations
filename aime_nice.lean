import Mathlib

open Finset Nat Set

def is_k_nice (N : ℕ) (k : ℕ) := ∃ a, 0 < a ∧ (a ^ k).divisors.card = N

/- For positive integers N and k, define N to be k-nice if there exists a positive integer a such that a^k has exactly N positive divisors. Find the number of positive integers less than 1000 that are neither 7-nice nor 8-nice. -/
theorem number_theory_96798 :
Set.ncard {N | 0 < N ∧ N < 1000 ∧ ¬(is_k_nice N 7) ∧ ¬(is_k_nice N 8)} = 749 := by
  -- N is k-nice iff N = 1 mod k.
  have characterization (N k : ℕ) : k > 1 → (is_k_nice N k ↔ N % k = 1) := by
    intro hk
    constructor
    · intro hN
      rw [is_k_nice] at hN
      rcases hN with ⟨a, a_pos, hN⟩
      have hN' : (a^k).divisors.card % k = N % k := by rw [hN]
      clear hN
      -- Use prime factorization of a^k
      rw [card_divisors (by positivity), Finset.prod_nat_mod, factorization_pow] at hN'
      simp at hN'
      rw [Finset.prod_congr rfl (fun x _ => mul_add_mod k (a.factorization x) 1)] at hN'
      simp at hN'
      rw [one_mod_eq_one.2 (by linarith), one_pow, one_mod_eq_one.2 (by linarith)] at hN'
      exact symm hN'
    intro hN
    rw [is_k_nice]
    -- Show that there exists b with N = b*k + 1
    have hN' : ∃ b, N = b * k + 1 := by
      use N / k
      rw [← mod_add_div N k, hN]
      have : 1 = (1 + k * (N / k)) % k := by
        simp
        symm
        exact one_mod_eq_one.2 (by linarith)
      nth_rw 3 [this]
      nth_rw 2 [add_comm]
      nth_rw 3 [mul_comm]
      rw [mod_add_div]
    rcases hN' with ⟨b, hb⟩
    use (2^b)
    constructor
    · positivity
    rw [card_divisors (by positivity)]
    rw [← pow_mul]
    cases b with
    | zero => simp; linarith
    | succ b =>
      have : (2 ^ ((b+1)*k)).primeFactors = {2} := primeFactors_prime_pow (by positivity) (by norm_num)
      rw [this, Finset.prod_singleton, factorization_pow]
      dsimp
      rw [Prime.factorization_self (by norm_num)]
      linarith

  -- The rest is just set manipulation to get what we want.
  let U := Finset.Ico 1 1000
  let A := (filter (fun n : ℕ => n % 7 = 1)) U
  let B := (filter (fun n : ℕ => n % 8 = 1)) U
  -- Evaluate the cardinalities of A and B
  have a_card : A.card = 143 := by sorry
  have b_card : B.card = 125 := by sorry
  have a_and_b : A ∩ B = (filter (fun n : ℕ => n % 56 = 1)) U := by sorry
  have a_and_b_card : (A ∩ B).card = 18 := by sorry
  -- Use Principle of Inclusion and Exclusion
  have a_or_b_card : (A ∪ B).card = 250 := by rw [card_union, a_card, b_card, a_and_b_card]
  -- Rewrite the set in question in terms of our defined sets
  have : {N | 0 < N ∧ N < 1000 ∧ ¬(is_k_nice N 7) ∧ ¬(is_k_nice N 8)} = U \ (A ∪ B) := by sorry
  rw [this, ncard_eq_toFinset_card']
  simp
  have subset : A ∪ B ⊆ U := by
    unfold A B
    exact union_subset (filter_subset _ _) (filter_subset _ _)
  rw [card_sdiff subset, card_Ico, a_or_b_card]
  
    
      
    
    
