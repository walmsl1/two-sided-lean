/-
TwoSided/Conv/StepForm.lean — a conversion level with a form, in the form in which Section 6 uses it; and Theorem 5.6.

Paper labels: `one:prop:convform` (Proposition 5.9), `lem:convlevel` (Lemma 5.7), `thm:expconv` (Theorem 5.6),
`def:expconv` (Definition 5.1), `lem:lognil` (Lemma 5.4), `sec:proof` (Section 6),
`subsec:construction` (Section 6.1).

  Theorem 5.6. "Let (K,t,e) be a block with ‖t‖ ≤ 1, let q be a polynomial with q(0) ≠ 0, σ ∈ {1,−1}, η ∈ (0,1], and
  let c_0 ≥ 1 be an integer. Then there is an exponential conversion step for (K,t,e) with target q, sign σ, and
  tolerance η, whose integer c is at least c_0."

  Proposition 5.9 is quoted in `TwoSided/Conv/Step.lean`.

  Lemma 5.7, last assertion: "for all p₊,p₋ ∈ 𝒯(K,t) there is g ∈ 𝒯(E,S) with
     ‖g(S) − ½ Σ_± (W^±)*p_±(t)W^±‖ ≤ 2 L(t) η."

Lean names.
* `convStepExists_of`: Proposition 5.9 with Lemma 5.7, the proposition `ConvStepExists` of `TwoSided/Conv/ConvStep.lean`.
* `exists_expconv`: Theorem 5.6, the case `β_K = 0` of Proposition 5.9.

`LogNilSpec` (Lemma 5.4) is a hypothesis of both; it is proved in `TwoSided/Conv/LogNil.lean`.
-/
import TwoSided.Conv.Step
import TwoSided.Conv.Level
import TwoSided.Conv.ConvStep

open Polynomial ContinuousLinearMap

noncomputable section

namespace TwoSided

open InvSubset

/-- **Proposition 5.9 with Lemma 5.7.** -/
theorem convStepExists_of (hN : LogNilSpec) : ConvStepExists := by
  intro A q σ η ε₃ c₀ ht hq hσ hη0 hη1 hε₃ _
  obtain ⟨B, J, c, hc, hX, hn, hcompat⟩ :=
    exists_expconv_form hN A.isBlock A.e_norm ht A.bal q hq hσ hη0 hη1 hε₃ c₀
  exact ⟨B, ⟨{
    J := J
    c := c
    c_ge := hc
    holdsX := hX
    N4 := fun hS _ _ hpp hpm => convlevel_test A.isBlock B.isBlock J ht hS hX.X1 hpp hpm
    form_norm := hn
    form_compat := hcompat }⟩⟩

/-- **Theorem 5.6** (`thm:expconv`): the case `β_K = 0` of Proposition 5.9. -/
theorem exists_expconv (hN : LogNilSpec) {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) (he : ‖e‖ = 1)
    (ht : ‖t‖ ≤ 1) (q : ℂ[X]) (hq : q.coeff 0 ≠ 0) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (c₀ : ℕ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : FiniteDimensional ℂ E)
      (S : E →L[ℂ] E) (v : E) (n : ℕ) (J : K →ₗᵢ[ℂ] E) (c : ℕ),
      IsBlock S v n ∧ ‖v‖ = 1 ∧ c₀ ≤ c ∧ HoldsX t S J q σ c η := by
  obtain ⟨B, J, c, hc, hX, -, -⟩ :=
    exists_expconv_form hN hb he ht (βK := 0) (fun _ _ => rfl) q hq hσ hη0 hη1 one_pos c₀
  exact ⟨B.K, B.nacg, B.ips, B.fd, B.t, B.e, B.d, J, c, B.isBlock, B.e_norm, hc, hX⟩

end TwoSided
