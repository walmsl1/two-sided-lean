/-
TwoSided/Common.lean — definitions that several parts of the development share.

Paper labels: `eq:tests` (2.1), `eq:Lt` (2.2), `subsec:blocks` (Section 2.1), `def:balanced` (Definition 2.1),
`def:expconv` (Definition 5.1), `subsec:construction` (Section 6.1).

  "For a block (K,t,e) of dimension d let
     𝒯(K,t) = {p ∈ z²ℂ[z] : deg p < d, ‖p(t)‖ ≤ 1}.                                              (2.1)
   The polynomials in this set are called tests."                                             (`NTests`)

  "L(t) = max{1, sup_{p ∈ 𝒯(K,t)} |p'|₁} < ∞."                                       (2.2)   (`Lconst`)

  Definition 5.1. "Let (K,t,e) be a block, q a polynomial, σ ∈ {1,−1}, and η > 0. An exponential
  conversion step for (K,t,e) with target q, sign σ, and tolerance η consists of a block (E,S,v), an
  isometry J : K → E, and an integer c ≥ 1 such that
  (X1) ‖S − JtJ*‖ ≤ η;
  (X2) max{‖e^{σcS}J − Jq(t)‖, ‖(e^{σcS})*J − Jq(t)*‖} ≤ η;
  (X3) ‖e^{σcS}‖ ≤ max{1, ‖q(t)‖} + η."                                                        (`HoldsX`)

  Section 6.1. "At the level n we are given the blocks (K_k,t_k,e_k), …; a bilinear form β_n on K_n
  which is balanced for t_n; …"                                                                (`FLevel`)

Conventions.
* A sign `σ ∈ {1,−1}` is an integer `σ : ℤ` with the hypothesis `σ = 1 ∨ σ = -1`. The exponent `σc` is the
  integer `σ * c`, so `e^{σcS}` is `exp (((σ * c : ℤ) : ℂ) • S)`.
* `exp` is `NormedSpace.exp`; at the pin it takes no field as an argument.
* The coefficient norm `|p|₁` is `InvSubset.l1`, and blocks are `InvSubset.IsBlock`, where `‖e‖ = 1` is not
  part of the predicate; it is a field of `FLevel` and of `NTower`.
* The paper's inner product is linear in the first variable, Mathlib's in the second.
-/
import StatementAppendix

open Polynomial ContinuousLinearMap NormedSpace

noncomputable section

namespace TwoSided

open InvSubset

/-- (2.1): the *tests* `𝒯(K,t) = {p ∈ z²ℂ[z] : deg p < d, ‖p(t)‖ ≤ 1}` of a block of dimension `d`. There is
no bound on the coefficients. (Since `d ≥ 1` for a block, the zero polynomial is a test, as in the paper,
where its degree is `−∞`.) -/
def NTests {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (t : K →L[ℂ] K) (d : ℕ) :
    Set ℂ[X] :=
  {p | X ^ 2 ∣ p ∧ p.natDegree < d ∧ ‖aeval t p‖ ≤ 1}

/-- (2.2): `L(t) = max{1, sup_{p ∈ 𝒯(K,t)} |p'|₁}`. For a block the supremum is over a bounded set
(`bddAbove_l1_derivative_NTests` in `TwoSided/Basic/Estimates.lean`), so it is the paper's number. -/
def Lconst {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (t : K →L[ℂ] K) (d : ℕ) : ℝ :=
  max 1 (sSup ((fun p : ℂ[X] => l1 (derivative p)) '' NTests t d))

/-- **"(X1)–(X3) hold for `(S, J, c)`"** (Definition 5.1), for the operator `t`, the target `q`, the sign
`σ` and the tolerance `η`. With blocks `(K, t, e)` and `(E, S, v)` this is an exponential conversion step; `S`
need not be nilpotent here. -/
structure HoldsX {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (t : K →L[ℂ] K) (S : E →L[ℂ] E) (J : K →ₗᵢ[ℂ] E) (q : ℂ[X]) (σ : ℤ) (c : ℕ) (η : ℝ) : Prop where
  c_pos : 1 ≤ c
  /-- (X1) -/
  X1 : ‖S - J.toContinuousLinearMap ∘L t ∘L adjoint J.toContinuousLinearMap‖ ≤ η
  /-- (X2), first norm -/
  X2_fwd : ‖exp (((σ * c : ℤ) : ℂ) • S) ∘L J.toContinuousLinearMap -
      J.toContinuousLinearMap ∘L aeval t q‖ ≤ η
  /-- (X2), second norm -/
  X2_adj : ‖adjoint (exp (((σ * c : ℤ) : ℂ) • S)) ∘L J.toContinuousLinearMap -
      J.toContinuousLinearMap ∘L adjoint (aeval t q)‖ ≤ η
  /-- (X3) -/
  X3 : ‖exp (((σ * c : ℤ) : ℂ) • S)‖ ≤ max 1 ‖aeval t q‖ + η

/-- A block with a balanced form: what Section 6.1 passes from one level to the next. `β ≠ 0` is not a
field. -/
structure FLevel where
  K : Type
  [nacg : NormedAddCommGroup K]
  [ips : InnerProductSpace ℂ K]
  [fd : FiniteDimensional ℂ K]
  d : ℕ
  t : K →L[ℂ] K
  e : K
  isBlock : IsBlock t e d
  e_norm : ‖e‖ = 1
  β : K →ₗ[ℂ] K →ₗ[ℂ] ℂ
  bal : IsBalanced β t

attribute [instance] FLevel.nacg FLevel.ips FLevel.fd

end TwoSided
