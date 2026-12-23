/-
TwoSided/Conv/ConvStep.lean — what Section 6 uses of Section 5, as a proposition: the structure `ConvStep`, and
`ConvStepExists`, the statement of the theorem `convStepExists` in `TwoSided/Assembly.lean`.

Paper labels: `sec:conversion` (Section 5), `one:prop:convform` (Proposition 5.9), `thm:expconv` (Theorem 5.6), `lem:convlevel` (Lemma 5.7),
`def:expconv` (Definition 5.1), `sec:proof` (Section 6), `subsec:construction` (Section 6.1).

  Theorem 5.6. "Let (K,t,e) be a block with ‖t‖ ≤ 1, let q be a polynomial with q(0) ≠ 0, σ ∈ {1,−1},
  η ∈ (0,1], and let c_0 ≥ 1 be an integer. Then there is an exponential conversion step for (K,t,e) with
  target q, sign σ, and tolerance η, whose integer c is at least c_0."

  Proposition 5.9. "Let (K,t,e), q, σ, η, and c_0 be as in Theorem 5.6, let β_K be a bilinear form on K which
  is balanced for t, and let ε_3 > 0. Then there are an exponential conversion step (E,S,v), J, c for (K,t,e)
  with target q, sign σ, and tolerance η, with c ≥ c_0, and a bilinear form β on E which is balanced for S,
  such that ‖β‖ ≤ ‖β_K‖ + ε_3,
     |β(Ja,Ja') − β_K(a,a')| ≤ (ε_3 + (η/2)(‖β_K‖ + ε_3))‖a‖‖a'‖   (a,a' ∈ K)."

  Lemma 5.7. "Let (K,t,e) be a block with ‖t‖ ≤ 1, and let (E,S,v), J, and c be an exponential conversion
  step for (K,t,e) with tolerance η and any target and sign, with ‖S‖ ≤ 1. Let V = J, W⁺ = W⁻ = J*, and
  Φ(X) = JXJ* for X ∈ 𝓑(K). Then W^±V = I, ½ Σ_± ‖W^±x‖² ≤ ‖x‖² for x ∈ E, the map Φ is a *-homomorphism with
  Φ(X)V = VX, ‖S − Φ(t)‖ ≤ η, and for all p₊,p₋ ∈ 𝒯(K,t) there is g ∈ 𝒯(E,S) with
     ‖g(S) − ½ Σ_± (W^±)*p_±(t)W^±‖ ≤ 2 L(t) η."

Of Lemma 5.7 only the last assertion is a field of `ConvStep`. The other ones are proved in
`TwoSided/Basic/Exp.lean` for every isometry `J` (`conjHom`), and `‖S − Φ(t)‖ ≤ η` is (X1).
-/
import TwoSided.Tower.Defs
import InvSubset.Blocks.MatrixNorm

open Polynomial ContinuousLinearMap

noncomputable section

namespace TwoSided

open InvSubset

/-- **A conversion level** from the block and form `A` to the block and form `B`, with the target `q`, the sign
`σ`, the tolerance `η`, the tolerance `ε₃` for the form, and the lower bound `c₀` for the exponent. -/
structure ConvStep (A B : FLevel) (q : ℂ[X]) (σ : ℤ) (η ε₃ : ℝ) (c₀ : ℕ) where
  J : A.K →ₗᵢ[ℂ] B.K
  c : ℕ
  c_ge : c₀ ≤ c
  /-- (X1)–(X3) -/
  holdsX : HoldsX A.t B.t J q σ c η
  /-- (N4), first sentence, with the error `2 L(t) η` (Lemma 5.7, last assertion). In Section 6.1
  `‖B.t‖ ≤ 1` holds because `‖A.t‖ + η ≤ 1`. -/
  N4 : ‖B.t‖ ≤ 1 → ∀ pp pm : ℂ[X], pp ∈ NTests A.t A.d → pm ∈ NTests A.t A.d →
    ∃ g ∈ NTests B.t B.d,
      ‖aeval B.t g - (1 / 2 : ℂ) •
          (J.toContinuousLinearMap ∘L aeval A.t pp ∘L adjoint J.toContinuousLinearMap +
            J.toContinuousLinearMap ∘L aeval A.t pm ∘L adjoint J.toContinuousLinearMap)‖ ≤
        2 * Lconst A.t A.d * η
  /-- Proposition 5.9, the two estimates -/
  form_norm : formNorm B.β ≤ formNorm A.β + ε₃
  form_compat : ∀ a a' : A.K,
    ‖B.β (J a) (J a') - A.β a a'‖ ≤ (ε₃ + η / 2 * (formNorm A.β + ε₃)) * ‖a‖ * ‖a'‖

/-- **Proposition 5.9 with Lemma 5.7.** -/
def ConvStepExists : Prop :=
  ∀ (A : FLevel) (q : ℂ[X]) (σ : ℤ) (η ε₃ : ℝ) (c₀ : ℕ), ‖A.t‖ ≤ 1 → q.coeff 0 ≠ 0 →
    (σ = 1 ∨ σ = -1) → 0 < η → η ≤ 1 → 0 < ε₃ → 1 ≤ c₀ →
    ∃ B : FLevel, Nonempty (ConvStep A B q σ η ε₃ c₀)

end TwoSided
