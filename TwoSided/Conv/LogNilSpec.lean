/-
TwoSided/Conv/LogNilSpec.lean — what Propositions 5.5 and 5.9 use of Lemma 5.4, as a proposition: the statement
of the theorem `logNilSpec` in `TwoSided/Conv/LogNil.lean`.

Paper labels: `lem:lognil` (Lemma 5.4), `prop:expnil` (Proposition 5.5), `one:prop:convform` (Proposition 5.9),
`eq:flip` (5.1).

  Lemma 5.4. "Let a ≥ 1, r = 1 − e^{−a}, and ℓ_r(z) = log 1/(1−rz) = Σ_{k≥1} (r^k/k) z^k (|z| < 1/r). For an
  integer N ≥ 1 and ζ ∈ ℂ let N_ζ = (ζ/a) ℓ_r(U_N) = (ζ/a) Σ_{k=1}^{N−1} (r^k/k) U_N^k, an operator on ℂ^N; ….
  Then:
  (a) N_ζ^N = 0, 𝒞N_ζ𝒞 = N_ζ*, and ‖N_ζ‖ ≤ |ζ|.
  (b) For every real number s, ‖e^{sN_ζ}‖ ≤ exp(max{0, Re(sζ)} + 2|sζ|/a).
  (c) The unit vector y = N^{−1/2} Σ_{j<N} u_j satisfies 𝒞y = y and
      ‖N_ζy − ζy‖ = ‖N_ζ*y − ζ̄y‖ ≤ (|ζ|/a) e^a N^{−1/2}."

The operators are not named here: the proofs of Propositions 5.5 and 5.9 use only (a), (b), (c). The identity
`𝒞N_ζ𝒞 = N_ζ*` is stated as "the flip form is balanced for `N_ζ`"; `InvSubset.isBalanced_flipForm_iff` says that
this is the same.
-/
import TwoSided.Common
import InvSubset.IH.Nilpotent.NZeta

open ContinuousLinearMap NormedSpace

namespace TwoSided

open InvSubset

/-- **Lemma 5.4**, for one `ζ` at a time. -/
def LogNilSpec : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∀ N : ℕ, 1 ≤ N → ∀ ζ : ℂ,
    ∃ (Nζ : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
      (y : EuclideanSpace ℂ (Fin N)),
      -- (a)
      Nζ ^ N = 0 ∧ IsBalanced (flipForm N) Nζ ∧ ‖Nζ‖ ≤ ‖ζ‖ ∧
      -- (b)
      (∀ s : ℝ, ‖exp ((s : ℂ) • Nζ)‖ ≤
        Real.exp (max 0 ((s : ℂ) * ζ).re + 2 * ‖(s : ℂ) * ζ‖ / a)) ∧
      -- (c)
      ‖y‖ = 1 ∧ flipC y = y ∧
      ‖Nζ y - ζ • y‖ ≤ ‖ζ‖ / a * Real.exp a * (√N)⁻¹ ∧
      ‖adjoint Nζ y - (starRingEnd ℂ ζ) • y‖ ≤ ‖ζ‖ / a * Real.exp a * (√N)⁻¹

end TwoSided
