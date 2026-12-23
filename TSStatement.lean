/-
TSStatement.lean — trusted statement file for the Lean verification of `two_sided.tex`, called "the paper"
below. Numbers and letters are those of the paper.

Paper labels: `thm:main` (Theorem 1.1), `def:balanced` (Definition 2.1).

It contains one definition, `TwoSided.MainTheorem`, the statement of Theorem 1.1. The vocabulary is that of
the first paper: it is imported from `Statement.lean` (namespace `InvSubset`), the trusted statement file of
the Lean project of that paper, on which this project depends. That file imports Mathlib alone. It defines
  `L2`                      the Hilbert space `ℓ²(ℕ, ℂ)`,
  `IsHypercyclic T x`       the orbit of `x` under `T` is dense,
  `IsCyclic T x`            the linear span of the orbit is dense,
  `IsWeaklyMixing T`        `T ⊕ T` is topologically transitive,
  `SatisfiesHC T`           the Hypercyclicity Criterion,
  `IsStronglyHypercyclic T` `X ∖ {0} ⊆ ⋃ₙ Tⁿ(U)` for every nonempty open `U`,
  `IsBalanced β T`          `β(Tx, y) = β(x, Ty)` for all `x, y`, as in Definition 2.1.
From Mathlib: `NormedSpace.exp T` is the sum of the series `Σ_k T^k / k!` in the Banach algebra of the
bounded operators on `ℓ²`; `spectrum ℂ T`; and `ContinuousLinearMap.adjoint`.

Nothing is assumed: the file contains no hypothesis of the theorem besides `0 < θ ≤ 1`.
-/
import Statement

open NormedSpace

noncomputable section

namespace TwoSided

open InvSubset

/-- **Theorem 1.1.** Let `0 < θ ≤ 1`. There are a quasinilpotent operator `T` on `ℓ²` with `‖T‖ ≤ θ` and a
bounded bilinear form `β ≠ 0` on `ℓ²` such that
(i) every nonzero vector of `ℓ²` is hypercyclic for `e^T`, `e^{-T}`, `(e^T)*`, and `(e^{-T})*`;
(ii) `β(Tx, y) = β(x, Ty)` for all `x, y ∈ ℓ²`.
Consequently `e^T` is invertible with spectrum `{1}`, `e^T` and `e^{-T}` are strongly hypercyclic, neither
`e^T ⊕ e^T` nor `e^{-T} ⊕ e^{-T}` has a cyclic vector, and neither `e^T` nor `e^{-T}` is weakly mixing or
satisfies the Hypercyclicity Criterion.

"Quasinilpotent" is stated as `spectrum ℂ T = {0}`: the only point of the spectrum is `0`. This is equivalent to
`‖T^n‖^{1/n} → 0` (`spectrum_eq_zero_iff_tendsto` in `TwoSided/Sanity.lean`).
"Invertible" is stated by exhibiting the inverse `e^{-T}`, on both sides. -/
def MainTheorem : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∃ T : L2 →L[ℂ] L2,
    -- `T` is quasinilpotent, and `‖T‖ ≤ θ`
    spectrum ℂ T = {0} ∧ ‖T‖ ≤ θ ∧
    -- (ii): a bounded bilinear form `β ≠ 0` which is balanced for `T`
    (∃ β : L2 →ₗ[ℂ] L2 →ₗ[ℂ] ℂ, β ≠ 0 ∧ (∃ C : ℝ, ∀ x y, ‖β x y‖ ≤ C * ‖x‖ * ‖y‖) ∧
      IsBalanced β T) ∧
    -- (i)
    (∀ x : L2, x ≠ 0 →
      IsHypercyclic (exp T) x ∧ IsHypercyclic (exp (-T)) x ∧
      IsHypercyclic (ContinuousLinearMap.adjoint (exp T)) x ∧
      IsHypercyclic (ContinuousLinearMap.adjoint (exp (-T))) x) ∧
    -- the consequences: `e^T` is invertible, with the inverse `e^{-T}`, and has the spectrum `{1}`
    exp T * exp (-T) = 1 ∧ exp (-T) * exp T = 1 ∧ spectrum ℂ (exp T) = {1} ∧
    -- `e^T` and `e^{-T}` are strongly hypercyclic
    IsStronglyHypercyclic (exp T) ∧ IsStronglyHypercyclic (exp (-T)) ∧
    -- `e^T ⊕ e^T` has no cyclic vector, and neither has `e^{-T} ⊕ e^{-T}`
    (∀ v : L2 × L2, ¬ IsCyclic ((exp T).prodMap (exp T)) v) ∧
    (∀ v : L2 × L2, ¬ IsCyclic ((exp (-T)).prodMap (exp (-T))) v) ∧
    -- neither `e^T` nor `e^{-T}` is weakly mixing or satisfies the Hypercyclicity Criterion
    ¬ IsWeaklyMixing (exp T) ∧ ¬ IsWeaklyMixing (exp (-T)) ∧
    ¬ SatisfiesHC (exp T) ∧ ¬ SatisfiesHC (exp (-T))

end TwoSided
