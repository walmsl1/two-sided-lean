/-
TwoSided/Tower/TowerTheorem.lean — what Section 6 uses of Section 3, as a proposition: the statement of the
theorem `towerTheorem` in `TwoSided/Assembly.lean`.

Paper labels: `sec:towers` (Section 3), `thm:normtower` (Theorem 3.2), `eq:tw-iota` (3.4), `eq:hat` (3.5), `lem:limitform` (Lemma 2.4),
`sec:proof` (Section 6), `subsec:mainproof` (Section 6.2).

  Theorem 3.2. "For every tower of norm type, with the isometries ι_n : K_n → ℓ² of (3.4), the following
  hold. (a) The operators ι_nt_nι_n* converge in the strong-* topology to an operator T on ℓ² with ‖T‖ ≤ 1, …
  (b) Every nonzero vector of ℓ² is cyclic for T and for T*. … (d) Suppose that for every q ∈ ℚ(i)[z] with
  q(0) ≠ 0 and each σ ∈ {1,−1} there are infinitely many conversion levels n with (q_n,σ_n) = (q,σ). Then
  every nonzero vector of ℓ² is hypercyclic for e^T, for e^{−T}, for (e^T)*, and for (e^{−T})*.
  (e) If (d_nτ̃_n)^{1/d_n} → 0 along some sequence of levels, then T is quasinilpotent."

  Section 6.2: "Since t̂_0^{d_0} = 0 and d_0 = 1, we have t̂_0 = 0, and therefore
  ‖T‖ ≤ ‖t̂_0‖ + τ̃_0 = Σ_{j≥1} τ_j ≤ θ, …". This is the case n = 0 of ‖T‖ ≤ ‖t_n‖ + τ̃_n, which follows from
  Theorem 3.2(a) with (3.5) for h(z) = z. The density of ⋃_n ι_nK_n is a hypothesis of Lemma 2.4.
-/
import TwoSided.Tower.Defs

open Polynomial ContinuousLinearMap NormedSpace Filter Topology

namespace TwoSided

open InvSubset

/-- **What Section 6 uses of Theorem 3.2**: (a) in part, (b), (d), (e). -/
def TowerTheorem : Prop :=
  ∀ 𝔗 : NTower, ∃ ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2, IsNEmbedding 𝔗 ι ∧
    Dense (⋃ n, Set.range (ι n)) ∧
    ∃ T : L2 →L[ℂ] L2,
      -- (a)
      (∀ x, Tendsto (fun n => ι n (𝔗.t n (adjoint (ι n).toContinuousLinearMap x)))
        atTop (𝓝 (T x))) ∧
      (∀ n, ‖T‖ ≤ ‖𝔗.t n‖ + tauTail 𝔗.τ n) ∧
      -- (b)
      (∀ x, x ≠ 0 → IsCyclic T x ∧ IsCyclic (adjoint T) x) ∧
      -- (d)
      (𝔗.RichTargets → ∀ x, x ≠ 0 →
        IsHypercyclic (exp T) x ∧ IsHypercyclic (exp (-T)) x ∧
        IsHypercyclic (adjoint (exp T)) x ∧ IsHypercyclic (adjoint (exp (-T))) x) ∧
      -- (e)
      ((∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k =>
          ((𝔗.d (φ k) : ℝ) * tauTail 𝔗.τ (φ k)) ^ (1 / (𝔗.d (φ k) : ℝ))) atTop (𝓝 0)) →
        spectrum ℂ T = {0})

end TwoSided
