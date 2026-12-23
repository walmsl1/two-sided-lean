/-
TwoSided/Step/SepStep.lean — what Section 6 uses of Section 4, as a proposition: the structure `SepStep`, and
`SepStepExists`, the statement of the theorem `sepStepExists` in `TwoSided/Assembly.lean`.

Paper labels: `sec:step` (Section 4), `one:cor:P` (Corollary 4.10), `one:prop:nrs` (Proposition 4.5), `lem:seplevel` (Lemma 4.6),
`one:def:step` (Definition 4.3), `sec:proof` (Section 6), `subsec:construction` (Section 6.1),
`def:normtower` (Definition 3.1).

  Corollary 4.10. "Let (K,t,e) be a block with ‖t‖ < 1, let 0 < τ ≤ 1 − ‖t‖ and δ > 0, and let β_K be a
  bilinear form on K which is balanced for t. Then there are a step as in Definition 4.3, with m = D, and a
  bilinear form β on K^{D'} such that (a)–(c) of Proposition 4.5 hold, β is balanced for S, and
     ‖β‖ ≤ (1+δ)‖β_K‖,   |β(Va,Vb) − β_K(a,b)| ≤ δ‖β_K‖‖a‖‖b‖   (a,b ∈ K)."

  Proposition 4.5. "… there is a number μ > 0 with the following properties.
  (a) Near. ‖S − t⊗I_{D'}‖ ≤ τ and ‖S‖ ≤ 1.
  (b) Reach. If v,w ∈ K^{D'} satisfy ‖v‖,‖w‖ ≤ 2 and ‖√2 ι₋*v‖ ≥ ½, ‖√2 ι₊*w‖ ≥ ½, then there is
      p ∈ 𝒯(K^{D'},S) with Re⟨p(S)v, w⟩ ≥ μ.
  (c) Split. For all p₋,p₊ ∈ 𝒯(K,t) there is g ∈ 𝒯(K^{D'},S) with
      ‖g(S) − ι₋p₋(t)ι₋* − ι₊p₊(t)ι₊*‖ ≤ 7 L(t) τ."

  Lemma 4.6. "… let W^± = √2 ι_±*, Φ(X) = X⊗I_{D'} (X ∈ 𝓑(K)). Then V is an isometry, W^±V = I,
  ½(‖W⁺v‖² + ‖W⁻v‖²) ≤ ‖v‖² for v ∈ K^{D'}, the map Φ is a *-homomorphism with Φ(I) = I and Φ(X)V = VX, and
  ½ Σ_± (W^±)*p_±(t)W^± = ι₋p₋(t)ι₋* + ι₊p₊(t)ι₊* for all polynomials p₊ and p₋."

So (b) and (c) are stated here with W^±, and `K^{D'}`, the slots and the parameters do not appear. The bound
`‖S‖ ≤ ‖t‖ + τ` is the one of Section 6.1; it gives `‖S‖ ≤ 1`, since `τ ≤ 1 − ‖t‖`.
-/
import TwoSided.Tower.Defs
import InvSubset.Blocks.MatrixNorm

open Polynomial ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

/-- **A separation level** from the block and form `A` to the block and form `B`, for the numbers `τ` and `δ`. -/
structure SepStep (A B : FLevel) (τ δ : ℝ) where
  V : A.K →ₗᵢ[ℂ] B.K
  Φ : (A.K →L[ℂ] A.K) →⋆ₙₐ[ℂ] (B.K →L[ℂ] B.K)
  Wp : B.K →L[ℂ] A.K
  Wm : B.K →L[ℂ] A.K
  μ : ℝ
  μ_pos : 0 < μ
  /-- `dim K^{D'} = D'd` with `D' ≥ D ≥ 2` -/
  dim : 2 * A.d ≤ B.d
  /-- (N1), first part (Lemma 4.6) -/
  inter : ∀ X : A.K →L[ℂ] A.K,
    Φ X ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L X
  /-- (N1), second part (Near) -/
  near : ‖B.t - Φ A.t‖ ≤ τ
  /-- from Near, since `Φ` is a contraction (Section 6.1) -/
  norm_le : ‖B.t‖ ≤ ‖A.t‖ + τ
  /-- (N3) (Lemma 4.6) -/
  N3_Wp : ∀ v, Wp (V v) = v
  N3_Wm : ∀ v, Wm (V v) = v
  N3_bessel : ∀ v, (‖Wp v‖ ^ 2 + ‖Wm v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  /-- (N4), first sentence, with the error `7 L(t) τ` (Split) -/
  N4 : ∀ pp pm : ℂ[X], pp ∈ NTests A.t A.d → pm ∈ NTests A.t A.d → ∃ g ∈ NTests B.t B.d,
    ‖aeval B.t g - (1 / 2 : ℂ) •
        (adjoint Wp ∘L aeval A.t pp ∘L Wp + adjoint Wm ∘L aeval A.t pm ∘L Wm)‖ ≤
      7 * Lconst A.t A.d * τ
  /-- (N5) (Reach) -/
  N5 : ∀ v w : B.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Wm v‖ → 1 / 2 ≤ ‖Wp w‖ →
    ∃ g ∈ NTests B.t B.d, μ ≤ (⟪w, aeval B.t g v⟫_ℂ).re
  /-- Corollary 4.10, the two estimates -/
  form_norm : formNorm B.β ≤ (1 + δ) * formNorm A.β
  form_compat : ∀ a b : A.K, ‖B.β (V a) (V b) - A.β a b‖ ≤ δ * formNorm A.β * ‖a‖ * ‖b‖

/-- **Corollary 4.10 with Proposition 4.5 and Lemma 4.6.** -/
def SepStepExists : Prop :=
  ∀ (A : FLevel) (τ δ : ℝ), ‖A.t‖ < 1 → 0 < τ → τ ≤ 1 - ‖A.t‖ → 0 < δ →
    ∃ B : FLevel, Nonempty (SepStep A B τ δ)

end TwoSided
