/-
TwoSided/Step/Exists.lean — the separation step with a form.

Paper labels: `one:cor:P` (Corollary 4.10), `one:thm:form` (Theorem 4.9), `lem:factors` (Lemma 4.2),
`one:def:step` (Definition 4.3), `one:eq:factors` (4.1), `one:prop:nrs` (Proposition 4.5), `tab:order` (Table 1),
`subsec:step-form` (Section 4.2).

Paper (`two_sided.tex`), Section 4.2, Corollary 4.10 (the step with a tail and a form). "Let (K,t,e) be a block with
‖t‖ < 1, let 0 < τ ≤ 1 - ‖t‖ and δ > 0, and let β_K be a bilinear form on K which is balanced for t. Then there are a
step as in Definition 4.3, with m = D, and a bilinear form β on K^{D'} such that (a)–(c) of Proposition 4.5 hold, β is
balanced for S, and

  ‖β‖ ≤ (1+δ)‖β_K‖,   |β(Va,Vb) - β_K(a,b)| ≤ δ‖β_K‖‖a‖‖b‖   (a,b ∈ K)."

Lean.
* `exists_step_with_form`. The step is `p : StepParams t e d` with `p.τ = τ`, `p.m = p.D`, and a number `ε > 0` with
  `ε‖Γ‖ ≤ τ`; `S` is `p.S ε`. That (a)–(c) of Proposition 4.5 hold is a theorem on every step
  (`TwoSided/Step/NRS.lean`), and is not part of the statement here.
* The order of the choices is that of the paper: `D` and the numbers `ω_j`, by `exists_multipliers` with `τ_* = τ/2`;
  `ϱ = min{τ, δτ/8}`; `m = D`; then `ε`.
-/
import TwoSided.Step.Form

open Polynomial ContinuousLinearMap

noncomputable section

namespace TwoSided

open InvSubset Step

/-- **`one:cor:P` (Corollary 4.10).** -/
theorem exists_step_with_form {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) (he : ‖e‖ = 1) (ht : ‖t‖ < 1) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : τ ≤ 1 - ‖t‖) {δ : ℝ} (hδ : 0 < δ) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced βK t) :
    ∃ p : StepParams t e d, p.τ = τ ∧ p.m = p.D ∧ ∃ ε : ℝ, 0 < ε ∧ ε * ‖p.Γ‖ ≤ p.τ ∧
      ∃ β : p.Space →ₗ[ℂ] p.Space →ₗ[ℂ] ℂ, IsBalanced β (p.S ε) ∧
        formNorm β ≤ (1 + δ) * formNorm βK ∧
        ∀ a b : K, ‖β (p.V a) (p.V b) - βK a b‖ ≤ δ * formNorm βK * ‖a‖ * ‖b‖ := by
  have hτ1 : τ ≤ 1 := hτ.trans (by linarith [norm_nonneg t])
  -- `D` and the numbers `ω_j`
  obtain ⟨D, ω, hD, hω, hfac⟩ := exists_multipliers d hb.1 (τ / 2) (by positivity) (by linarith)
  -- `ϱ`, and `m = D`
  let p : StepParams t e d :=
    { block := hb, e_norm := he, norm_t_lt := ht, τ := τ, τ_pos := hτ0, τ_le := hτ
      ϱ := min τ (δ * τ / 8), ϱ_pos := lt_min hτ0 (by positivity), ϱ_le := (min_le_left _ _).trans hτ1
      D := D, D_ge := hD, m := D, ω := ω, ω_le := hω, factors := hfac }
  have hm : p.D ≤ p.m := le_rfl
  have hϱ : p.ϱ ≤ 1 - ‖t‖ := (min_le_left _ _).trans hτ
  have hϱ' : 4 * p.ϱ / p.τ ≤ δ / 2 := by
    rw [div_le_iff₀ p.τ_pos]
    have : p.ϱ ≤ δ * τ / 8 := min_le_right _ _
    change 4 * p.ϱ ≤ δ / 2 * τ
    linarith
  have hF := formNorm_nonneg βK
  have hG := formNorm_nonneg (p.stepGamma βK)
  -- `ε`
  obtain ⟨ε, hε, hεΓ, hεγ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * ‖p.Γ‖ ≤ p.τ ∧
      ε * formNorm (p.stepGamma βK) ≤ δ / 2 * formNorm βK := by
    rcases hF.eq_or_lt with h0 | h0
    · -- if `β_K = 0`, then `Ω = 0` and `γ_Ω = 0`
      obtain ⟨ε, hε, -, hεΓ⟩ := p.exists_ε one_pos
      refine ⟨ε, hε, hεΓ, ?_⟩
      have h1 : βK = 0 := LinearMap.ext₂ fun a b => by
        have := norm_apply_le_formNorm βK a b
        rw [← h0, zero_mul, zero_mul] at this
        simpa using this
      rw [h1, StepParams.stepGamma_zero, formNorm_zero, formNorm_zero, mul_zero, mul_zero]
    · obtain ⟨ε, hε, h1, hεΓ⟩ := p.exists_ε
        (δ := δ / 2 * formNorm βK / (formNorm (p.stepGamma βK) + 1)) (by positivity)
      refine ⟨ε, hε, hεΓ, ?_⟩
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
  refine ⟨p, rfl, rfl, ε, hε, hεΓ, p.stepForm βK ε, StepParams.isBalanced_stepForm βK ε, ?_, fun a b => ?_⟩
  · refine (StepParams.formNorm_stepForm_le hm hϱ hβ hε).trans ?_
    have := mul_le_mul_of_nonneg_right hϱ' hF
    linarith
  · refine (StepParams.norm_stepForm_V_sub_le hm hβ hε a b).trans ?_
    have h1 : ε * formNorm (p.stepGamma βK) ≤ δ * formNorm βK := hεγ.trans (by nlinarith)
    gcongr

end TwoSided
