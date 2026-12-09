import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

noncomputable def tangZhangPolynomial {n : ℕ} (z : Fin n → ℂ) : Polynomial ℂ :=
  Polynomial.X * ∏ j, (Polynomial.X - Polynomial.C (z j))

noncomputable def tangZhangCoefficient (n : ℕ) (p : ℝ) : ℝ :=
  (((n : ℝ) + 1) ^ p + n - 1) / n

/-- Tang–Zhang Conjecture 1.13, including the equality condition at `p = 1`. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (z : Fin n → ℂ), (∀ j, z j ≠ 0) →
    ∀ (p : ℝ), 1 ≤ p →
      let lhs :=
        ((Polynomial.derivative (tangZhangPolynomial z)).roots.map
          (fun w => ‖w‖ ^ (-p))).sum
      let rhs := tangZhangCoefficient n p * ∑ j, ‖z j‖ ^ (-p)
      lhs ≤ rhs ∧ (lhs = rhs ↔ ∀ i j, z i = z j)
