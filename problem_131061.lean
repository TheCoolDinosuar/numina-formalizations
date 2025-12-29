import Mathlib

open Nat

-- If x and y are solutions to y * (3 * y - 1) = x * (x + 1), we can construct a larger solution
lemma l_key {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : y * (3 * y - 1) = x * (x + 1)) :
    (4 * x + 7 * y + 1) * (3 * (4 * x + 7 * y + 1) - 1) = (7 * x + 12 * y + 1) * ((7 * x + 12 * y + 1) + 1) := by
  zify at *
  simp
  rw [cast_sub (show 1 ≤ 3 * y by linarith)] at h
  simp at h
  rw [← sub_eq_zero] at h
  rw [← sub_eq_zero]
  have key (a b : ℤ) : (4 * a + 7 * b + 1) * (3 * (4 * a + 7 * b + 1) - 1) - (7 * a + 12 * b + 1) * ((7 * a + 12 * b + 1) + 1) = b * (3 * b - 1) - a * (a + 1) := by linarith
  rw [key (x : ℤ) (y : ℤ)]
  tauto

mutual

-- Define sequences that will show that the Diophantine equation has infinitely many solutions by construction
def x_seq : ℕ → ℕ 
  | zero => 1
  | succ k => 7 * (x_seq k) + 12 * (y_seq k) + 10

def y_seq : ℕ → ℕ 
  | zero => 1
  | succ k => 4 * (x_seq k) + 7 * (y_seq k) + 1

end

/- 14 Prove using elementary methods: There exist infinitely many triangular numbers that are also pentagonal numbers (i.e., numbers of the form $\frac{1}{2} k(3 k-1)$, where $k$ is a positive integer). -/
theorem number_theory_131061 :
    ∀ n : ℕ, ∃ m > n, ∃ x y, m = x * (3 * x - 1) / 2 ∧ m = y * (y + 1) / 2 := by
  intro n
  let x := x_seq n
  let y := y_seq n
  use y * (3 * y - 1)
