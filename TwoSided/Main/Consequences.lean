/-
TwoSided/Main/Consequences.lean — the paragraph "The consequences" of the proof of Theorem 1.1, for every
quasinilpotent operator with (i) and (ii). It does not use the construction.

Paper labels: `thm:main` (Theorem 1.1), `subsec:mainproof` (Section 6.2),
`def:balanced` (Definition 2.1), `lem:balanced` (Lemma 2.2).

  Theorem 1.1, last sentence. "Consequently e^T is invertible with spectrum {1}, e^T and e^{−T} are strongly
  hypercyclic, neither e^T ⊕ e^T nor e^{−T} ⊕ e^{−T} has a cyclic vector, and neither e^T nor e^{−T} is weakly
  mixing or satisfies the Hypercyclicity Criterion."

  Section 6.2. "The consequences. The operator g(T) = Σ_{k≥0} T^k/(k+1)! commutes with T, and
  e^T − I = T g(T). Hence (e^T − I)^N = T^N g(T)^N and ‖(e^T − I)^N‖^{1/N} ≤ ‖T^N‖^{1/N}‖g(T)‖ → 0 as N → ∞,
  because T is quasinilpotent. So e^T − I is quasinilpotent as well; that is, 1 is the only point of the spectrum
  of e^T. In particular e^T is invertible, with the inverse e^{−T}. Moreover
  ‖e^T − I‖ ≤ e^{‖T‖} − 1 ≤ e^θ − 1 ≤ 2θ, because the function s ↦ e^s − 1 is convex and e − 1 ≤ 2. The form β is
  balanced for e^T and for e^{−T} (see the remark after Definition 2.1). By Lemma 2.2(a) and (b), neither
  e^T ⊕ e^T nor e^{−T} ⊕ e^{−T} has a cyclic vector, and neither e^T nor e^{−T} is weakly mixing. An operator A
  which satisfies the Hypercyclicity Criterion has the property that A ⊕ A is hypercyclic [Bès–Peris 1999,
  Theorem 2.3]; so neither e^T nor e^{−T} satisfies it. Finally, let U ⊆ ℓ² be a nonempty open set and x ≠ 0.
  By (i) there is an integer N ≥ 0 with (e^{−T})^N x ∈ U, that is, x ∈ (e^T)^N(U). So every nonzero vector lies in
  (e^T)^N(U) for some N; that is, e^T is strongly hypercyclic […]. Exchanging T and −T gives the same for e^{−T}."

Lean.
* `exists_exp_sub_one_eq_mul`, `spectrum_exp_eq_singleton_one`: **the spectrum of `e^T` is `{1}`**, by the
  paper's argument, in any Banach algebra.
* `norm_exp_sub_one_le`, `norm_exp_sub_one_le_two_mul`: the sentence "Moreover …". It is no part of Theorem 1.1.
* `Consequences`, `consequences`: the last sentence of Theorem 1.1. The Hypercyclicity Criterion is excluded
  because it implies weak mixing (`InvSubset.not_HC_of_balanced`), so the theorem of Bès and Peris
  is not used.
Differences from the paper: `DEVIATIONS.md`, TS-6.
-/
import TSStatement
import TwoSided.Basic.Exp
import TwoSided.Sanity
import InvSubset.Dynamics.Balanced
import InvSubset.Dynamics.Criterion

open ContinuousLinearMap NormedSpace Filter Topology

noncomputable section

namespace TwoSided

open InvSubset

/-! ### The spectrum of `e^T` -/

section Spectrum

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- `e^a − 1 = ag` with `g = Σ_{k≥0} a^k/(k+1)!`, and `g` commutes with `a`. -/
theorem exists_exp_sub_one_eq_mul (a : A) : ∃ g : A, Commute a g ∧ exp a - 1 = a * g := by
  -- the series of `e^a` without its first term
  have h1 : HasSum (fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹) • a ^ (k + 1)) (exp a - 1) := by
    have h := (hasSum_nat_add_iff' 1).2 (exp_series_hasSum_exp' (𝕂 := ℂ) a)
    simpa using h
  have hs : Summable fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹) • a ^ k := by
    refine Summable.of_norm_bounded (norm_expSeries_summable' (𝕂 := ℂ) a) fun k => ?_
    rw [norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
    have h0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    exact inv_anti₀ h0 (by exact_mod_cast Nat.factorial_le k.le_succ)
  refine ⟨∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) • a ^ k, ?_, ?_⟩
  · exact Commute.tsum_right _ fun k => (Commute.pow_right (Commute.refl a) k).smul_right _
  · refine h1.unique ((hs.hasSum.mul_left a).congr_fun fun k => ?_)
    rw [mul_smul_comm, pow_succ']

/-- If `a` is quasinilpotent, then so is every product `ag` with `ag = ga`:
`‖(ag)^n‖^{1/n} ≤ ‖a^n‖^{1/n}‖g‖ → 0`. -/
theorem spectrum_mul_eq_zero [Nontrivial A] {a g : A} (ha : spectrum ℂ a = {0}) (h : Commute a g) :
    spectrum ℂ (a * g) = {0} := by
  rw [spectrum_eq_zero_iff_tendsto] at ha ⊢
  have hlim := ha.mul_const ‖g‖
  rw [zero_mul] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  calc ‖(a * g) ^ n‖ ^ (1 / n : ℝ) ≤ (‖a ^ n‖ * ‖g‖ ^ n) ^ (1 / n : ℝ) := by
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by positivity)
        rw [h.mul_pow]
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_pow_le' g (by omega)) (norm_nonneg _))
    _ = ‖a ^ n‖ ^ (1 / n : ℝ) * ‖g‖ := by
        rw [Real.mul_rpow (norm_nonneg _) (by positivity), one_div,
          Real.pow_rpow_inv_natCast (norm_nonneg _) hn0]

/-- **If `a` is quasinilpotent, then the spectrum of `e^a` is `{1}`**, by the elementary argument. -/
theorem spectrum_exp_eq_singleton_one [Nontrivial A] {a : A} (ha : spectrum ℂ a = {0}) :
    spectrum ℂ (exp a) = {1} := by
  obtain ⟨g, hg, h⟩ := exists_exp_sub_one_eq_mul a
  have h0 : spectrum ℂ (exp a - 1) = {0} := h ▸ spectrum_mul_eq_zero ha hg
  have h1 : exp a = algebraMap ℂ A 1 + (exp a - 1) := by rw [map_one]; abel
  rw [h1, ← spectrum.singleton_add_eq, h0, Set.singleton_add_singleton, add_zero]

/-- `‖e^a − 1‖ ≤ e^{‖a‖} − 1`. -/
theorem norm_exp_sub_one_le (a : A) : ‖exp a - 1‖ ≤ Real.exp ‖a‖ - 1 := by
  have h1 : HasSum (fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹) • a ^ (k + 1)) (exp a - 1) := by
    have h := (hasSum_nat_add_iff' 1).2 (exp_series_hasSum_exp' (𝕂 := ℂ) a)
    simpa using h
  have h2 : HasSum (fun k : ℕ => (((k + 1).factorial : ℝ)⁻¹) • ‖a‖ ^ (k + 1))
      (Real.exp ‖a‖ - 1) := by
    have h := (hasSum_nat_add_iff' 1).2 (exp_series_hasSum_exp' (𝕂 := ℝ) ‖a‖)
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa using h
  refine h1.norm_le_of_bounded h2 fun k => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' a k.succ_pos) (by positivity)

/-- `‖e^T − I‖ ≤ e^{‖T‖} − 1 ≤ e^θ − 1 ≤ 2θ`, as in Section 6.2. -/
theorem norm_exp_sub_one_le_two_mul {a : A} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (ha : ‖a‖ ≤ θ) :
    ‖exp a - 1‖ ≤ 2 * θ := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.2 h1) h0
    (sub_add_cancel 1 θ)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hc
  have h3 := Real.exp_one_lt_three
  have := norm_exp_sub_one_le a
  have := Real.exp_le_exp.2 ha
  nlinarith

end Spectrum

/-! ### The consequences -/

/-- `e^T` as an invertible operator, with the inverse `e^{-T}`. -/
def expEquiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (T : X →L[ℂ] X) :
    X ≃L[ℂ] X :=
  ContinuousLinearEquiv.equivOfInverse (exp T) (exp (-T))
    (fun x => congrArg (fun S : X →L[ℂ] X => S x) (exp_neg_mul_exp T))
    (fun x => congrArg (fun S : X →L[ℂ] X => S x) (exp_mul_exp_neg T))

/-- If every nonzero vector is hypercyclic for `e^{-T}`, then `e^T` is strongly hypercyclic. -/
theorem isStronglyHypercyclic_exp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : X →L[ℂ] X} (h : ∀ x, x ≠ 0 → IsHypercyclic (exp (-T)) x) : IsStronglyHypercyclic (exp T) :=
  (isStronglyHypercyclic_iff (expEquiv T)).2 h

/-- **The last sentence of Theorem 1.1**, as in `MainTheorem`. -/
def Consequences (T : L2 →L[ℂ] L2) : Prop :=
  exp T * exp (-T) = 1 ∧ exp (-T) * exp T = 1 ∧ spectrum ℂ (exp T) = {1} ∧
    IsStronglyHypercyclic (exp T) ∧ IsStronglyHypercyclic (exp (-T)) ∧
    (∀ v : L2 × L2, ¬ IsCyclic ((exp T).prodMap (exp T)) v) ∧
    (∀ v : L2 × L2, ¬ IsCyclic ((exp (-T)).prodMap (exp (-T))) v) ∧
    ¬ IsWeaklyMixing (exp T) ∧ ¬ IsWeaklyMixing (exp (-T)) ∧
    ¬ SatisfiesHC (exp T) ∧ ¬ SatisfiesHC (exp (-T))

/-- **"The consequences"** (Section 6.2), for every quasinilpotent `T` on `ℓ²` for which every nonzero vector is
hypercyclic for `e^T` and `e^{-T}`, and every bounded form `β ≠ 0` balanced for `T`. -/
theorem consequences {T : L2 →L[ℂ] L2} (hT : spectrum ℂ T = {0})
    (hi : ∀ x : L2, x ≠ 0 → IsHypercyclic (exp T) x ∧ IsHypercyclic (exp (-T)) x)
    {β : L2 →ₗ[ℂ] L2 →ₗ[ℂ] ℂ} (hβ0 : β ≠ 0) (hβ : ∃ C : ℝ, ∀ x y, ‖β x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hii : IsBalanced β T) : Consequences T := by
  have : Nontrivial L2 := ⟨unitVec 0, 0, fun h => by
    have := congrArg norm h
    simp [unitVec] at this⟩
  have hc : Continuous fun p : L2 × L2 => β p.1 p.2 := by
    obtain ⟨C, hC⟩ := hβ
    exact (β.mkContinuous₂ C hC).continuous₂
  have h1 : IsBalanced β (exp T) := hii.exp hβ
  have h2 : IsBalanced β (exp (-T)) := hii.neg.exp hβ
  exact ⟨exp_mul_exp_neg T, exp_neg_mul_exp T, spectrum_exp_eq_singleton_one hT,
    isStronglyHypercyclic_exp fun x hx => (hi x hx).2,
    isStronglyHypercyclic_exp fun x hx => by rw [neg_neg]; exact (hi x hx).1,
    not_isCyclic_prodMap_of_balanced _ β hc hβ0 h1, not_isCyclic_prodMap_of_balanced _ β hc hβ0 h2,
    not_weaklyMixing_of_balanced _ β hc hβ0 h1, not_weaklyMixing_of_balanced _ β hc hβ0 h2,
    not_HC_of_balanced _ β hc hβ0 h1, not_HC_of_balanced _ β hc hβ0 h2⟩

end TwoSided
