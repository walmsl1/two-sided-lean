import TSStatement
import TwoSided.Tower.TowerTheorem
import TwoSided.Step.SepStep
import TwoSided.Conv.ConvStep
import TwoSided.Conv.LogNilSpec
import TwoSided.Basic.Estimates
import TwoSided.Basic.Exp
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! Smoke tests on the trusted file `TSStatement.lean` and on the shared definitions. They are not part of the
claim: they guard against definitions that are accidentally empty, unsatisfiable or different from the paper's.

Paper labels: `thm:main` (Theorem 1.1), `subsec:blocks` (Section 2.1),
`def:normtower` (Definition 3.1), `thm:normtower` (Theorem 3.2), `def:expconv` (Definition 5.1),
`sec:proof` (Section 6), `subsec:construction` (Section 6.1).

  Section 6.1. We start with "(K_0,t_0,e_0) = (ℂ,0,1) and with the form β_0(a,b) = ab on K_0 = ℂ".

Contents.
* `MainTheorem` and the propositions from which Section 6 is proved type-check, and so does the implication which
  `mainTheorem_of_steps` in `TwoSided/Main/Theorem.lean` proves.
* "Quasinilpotent": `spectrum ℂ T = {0}` if and only if `‖T^n‖^{1/n} → 0`: `spectrum_eq_zero_iff_tendsto`.
* `exp T` is the sum of the series `Σ_k T^k/k!`, and `e^T e^{-T} = 1`.
* `(ℂ, 0, 1)` is a block, and with the form `β_0(a, b) = ab` it is a level of the construction (`baseLevel`).
* Definition 5.1 can be satisfied: (X1)–(X3) hold for `S = t = 0`, `J = I`, `q = 1`, every sign and every `c ≥ 1`. -/

open Polynomial Filter Topology ContinuousLinearMap NormedSpace

noncomputable section

namespace TwoSided

open InvSubset

/-! ### The statements type-check -/

example : Prop := MainTheorem

/-- The implication which `mainTheorem_of_steps` in `TwoSided/Main/Theorem.lean` proves, with the hypotheses in
another order. Here it is only written down as a proposition. -/
example : Prop := TowerTheorem → SepStepExists → ConvStepExists → MainTheorem

example : Prop := LogNilSpec

/-! ### "Quasinilpotent" -/

/-- **`spectrum ℂ T = {0}` if and only if `‖T^n‖^{1/n} → 0`**, by Gelfand's formula. So
`MainTheorem` says the same whichever of the two is taken as the definition of "quasinilpotent". -/
theorem spectrum_eq_zero_iff_tendsto {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [Nontrivial A] (a : A) :
    spectrum ℂ a = {0} ↔ Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / n : ℝ)) atTop (𝓝 0) := by
  have hG := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a
  constructor
  · intro h
    have h0 : spectralRadius ℂ a = 0 := by simp [spectralRadius_eq_of_unital, h]
    rw [h0] at hG
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hG
    refine this.congr fun n => ?_
    exact ENNReal.toReal_ofReal (by positivity)
  · intro h
    have h0 : spectralRadius ℂ a = 0 := by
      refine tendsto_nhds_unique hG ?_
      simpa using ENNReal.tendsto_ofReal h
    refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨spectrum.nonempty a, fun z hz => ?_⟩
    have hz' : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ a := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ a) => (‖k‖₊ : ENNReal)) z hz
    simpa [h0] using hz'

/-- The same for the operators of `MainTheorem`. -/
example (T : L2 →L[ℂ] L2) :
    spectrum ℂ T = {0} ↔ Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / n : ℝ)) atTop (𝓝 0) := by
  have : Nontrivial L2 := ⟨unitVec 0, 0, fun h => by
    have := congrArg norm h
    simp [unitVec] at this⟩
  exact spectrum_eq_zero_iff_tendsto T

/-! ### The exponential -/

/-- `exp T` is `Σ_k T^k/k!`, with convergence in the operator norm. -/
example (T : L2 →L[ℂ] L2) : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • T ^ k) (exp T) := hasSum_exp T

example (T : L2 →L[ℂ] L2) : exp T * exp (-T) = 1 := exp_mul_exp_neg T

/-! ### The base block -/

/-- `(ℂ, 0, 1)` is a block of dimension `1`. -/
theorem isBlock_base : IsBlock (0 : ℂ →L[ℂ] ℂ) (1 : ℂ) 1 := by
  refine ⟨le_rfl, Module.finrank_self ℂ, pow_one _, ?_⟩
  rw [eq_top_iff]
  intro x _
  have h : x = x • ((0 : ℂ →L[ℂ] ℂ) ^ ((⟨0, Nat.one_pos⟩ : Fin 1) : ℕ)) (1 : ℂ) := by simp
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The base level with a form `β_0(a, b) = ab`, so `FLevel` is not empty. -/
def baseLevel : FLevel where
  K := ℂ
  d := 1
  t := 0
  e := 1
  isBlock := isBlock_base
  e_norm := norm_one
  β := LinearMap.mul ℂ ℂ
  bal := fun x y => by simp

/-! ### Definition 5.1 -/

/-- (X1)–(X3) can be satisfied. -/
example (σ : ℤ) (c : ℕ) (hc : 1 ≤ c) (η : ℝ) (hη : 0 ≤ η) :
    HoldsX (0 : ℂ →L[ℂ] ℂ) (0 : ℂ →L[ℂ] ℂ) LinearIsometry.id 1 σ c η where
  c_pos := hc
  X1 := by simpa using hη
  X2_fwd := by
    rw [smul_zero, exp_zero, map_one]
    exact (norm_eq_zero.2 (by ext; simp)).trans_le hη
  X2_adj := by
    have h1 : adjoint (1 : ℂ →L[ℂ] ℂ) = 1 := star_one (ℂ →L[ℂ] ℂ)
    have h2 : aeval (0 : ℂ →L[ℂ] ℂ) (1 : ℂ[X]) = 1 := map_one _
    rw [smul_zero, exp_zero, h2, h1]
    exact (norm_eq_zero.2 (by ext; simp)).trans_le hη
  X3 := by
    rw [smul_zero, exp_zero, map_one]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right hη)

end TwoSided
