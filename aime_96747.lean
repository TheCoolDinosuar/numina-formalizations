import Mathlib

/- The function ff defined by f(x)=(ax+b)/(cx+d), where a,b,c and d are nonzero real numbers, has the properties f(19)=19, f(97)=97 and f(f(x))=x for all values except -d/c. Find the unique number that is not in the range of f. -/

theorem algebra_96747 {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
(hd : d ≠ 0) (f : ℝ → ℝ) (hf : ∀ x, f x = (a * x + b) / (c * x + d))
(h19 : f 19 = 19) (h97 : f 97 = 97) (hff : ∀ x ≠ (-d / c), f (f x) = x) :
∀ y, (¬∃ x, f x = y) → y = 58 := by
  intro y hy
  -- Show that y must be equal to -d/c
  have uniqueness : y = - d/c := by
    -- Take the contrapositive
    contrapose! hy
    use f y
    exact hff y hy
  -- Show that any element in the range of f is not -d/c
  have in_range : ∀ r, (∃ x, f x = r) → r ≠ - d/c := by
    intro r hr₁ hr₂
    have not_in_range : ¬ ∃ x, f x = -d/c := by
      rw [uniqueness] at hy
      exact hy
    rw [← hr₂] at not_in_range
    exact not_in_range hr₁
  rw [uniqueness]
  -- Show a = -d through the fact f(b/d)=0.
  -- This argument is quite delicate because we need to avoid dividing by 0.
  have h_a_d : a = -d := by
    have fact1 : f 0 = b/d := by
      calc
      f 0 = (a * 0 + b) / (c * 0 + d) := hf 0
      _ = b/d := by simp
    have fact2 : 0 ≠ - d/c := by
      intro h
      symm at h
      apply (div_eq_zero_iff).1 at h
      rcases h with hd' | hc'
      · rw [neg_eq_zero] at hd'
        exact hd hd'
      exact hc hc'
    have fact3 : f (b/d) = 0 := by
      rw [← fact1, hff 0 fact2]
    have fact4 : b/d ≠ -d/c :=  by
      apply in_range
      use 0
    rw [hf (b/d)] at fact3
    apply div_eq_zero_iff.1 at fact3
    rcases fact3 with eq1 | eq2
    · rw [← mul_div_assoc, mul_comm, mul_div_assoc] at eq1
      nth_rw 2 [← mul_one b] at eq1
      rw [← mul_add] at eq1
      apply mul_eq_zero.1 at eq1
      rcases eq1 with b_eq_zero | h
      · exfalso
        exact hb b_eq_zero
      field_simp at h
      linarith
    exfalso
    field_simp at eq2
    have : b/d = -d/c := by field_simp; linarith
    exact fact4 this
  rw [h_a_d] at hf
  have eq1 : b = 361*c + 38*d := by
    have : 19 ≠ - d/c := by
      apply in_range
      use 19
    rw [hf 19] at h19
    have nonzero : c * 19 + d ≠ 0 := by sorry
    sorry
  have eq2 : b = 9409*c + 194*d := by
    have : 97 ≠ - d/c := by
      apply in_range
      use 97
    rw [hf 97] at h97
    have nonzero : c * 97 + d ≠ 0 := by sorry
    sorry
  rw [eq1] at eq2
  field_simp
  linarith
