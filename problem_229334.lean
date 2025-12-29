import Mathlib

open Topology Filter Real Complex TopologicalSpace Finset
open Set
open scoped BigOperators

/- 28.45. The functions $f(x)$ and $g(x)$ are differentiable on the interval $[a, b]$, and the derivative $g'(x)$ does not vanish at any interior point of this interval. Prove that there exists an interior point $x_0$ of the interval $[a, b]$ such that


$$

\frac{f(b)-f(a)}{g(b)-g(a)}=\frac{f'\left(x_{0}\right)}{g'\left(x_{0}\right)} \quad(\text{Cauchy})

$$


## 28.8. Inequalities -/
theorem calculus_229334 {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Set.Ioo a b))
    (hg : DifferentiableOn ℝ g (Set.Ioo a b)) (hfg : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) :
    ∃ x ∈ Set.Ioo a b, (f b - f a) / (g b - g a) = (derivWithin f (Ioo a b) x) / (derivWithin g (Ioo a b) x) :=
  let F x := (f b - f a) * (g x - g a) - (f x - f a) * (g b - g a)
  have deriv_F : ∀ x ∈ Set.Ioo a b, derivWithin F (Ioo a b) x = (f b - f a) * (derivWithin g (Ioo a b) x) - (g b - g a) * (derivWithin f (Ioo a b) x) := by
    intro x hx
    unfold F
    have lhs_do : DifferentiableWithinAt ℝ (fun x => (f b - f a) * (g x - g a)) (Ioo a b) x := by
      apply DifferentiableWithinAt.const_mul
      apply DifferentiableWithinAt.sub_const
      exact hg x hx
    have rhs_do : DifferentiableWithinAt ℝ (fun x => (f x - f a) * (g b - g a)) (Ioo a b) x := by
      apply DifferentiableWithinAt.mul_const
      apply DifferentiableWithinAt.sub_const
      exact hf x hx
    #check derivWithin_sub
    rw [derivWithin_sub (by fun_prop) (lhs_do x hx) (rhs_do x hx)]
    
