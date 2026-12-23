import InvSubset.Blocks.Hankel

/-!
# The model of the exponential conversion step

Paper labels: `lem:model` (Lemma 5.3), `subsec:expconv` (Section 5.1).

Paper (`two_sided.tex`), Section 5.1:

> **Lemma 5.3.** Let `t` be a nilpotent operator on a Hilbert space `K` of dimension `d`, let `h` be
> an entire function, and let `ζ_1, …, ζ_d` be distinct zeros of `h`. Then there is an operator `S_0`
> on `K` which is diagonalizable with the eigenvalues `ζ_1, …, ζ_d` and satisfies
> `‖S_0 - t‖ = max_k |ζ_k|` and `h(S_0) = 0`. In particular, if `q` is a polynomial, `σ ∈ {1,-1}`,
> `c` is a real number, and `e^{σcζ_k} = q(ζ_k)` for all `k`, then `e^{σcS_0} = q(S_0)`. One such
> operator is given by `S_0φ_k = tφ_k + ζ_kφ_k` for every `k`, where `φ_1, …, φ_d` is any orthonormal
> basis of `K` such that `tφ_k` lies in the span of `φ_1, …, φ_{k-1}` for every `k`.

The Lean follows the last sentence: `S0 t φ ζ` is a definition for a fixed basis `φ`, followed by its
properties. The basis is indexed by `Fin d`, that is, from `0`.

Lean names.
* `IsStrictUpper t φ`: `tφ_k` lies in the span of the `φ_j`, `j < k`.
* `exists_isStrictUpper`: such an orthonormal basis exists for the operator of a block. (Gram-Schmidt
  on `t^{d-1}e, …, te, e`; the paper uses the flag of the kernels of the powers of `t`.)
* `S0 t φ ζ`, `S0_apply_basis`, `S0_zero`; `norm_S0_sub`: `‖S0 - t‖ = ‖ζ‖`, the sup norm of
  `ζ : Fin d → ℂ`, which is the paper's `max_k |ζ_k|`; `norm_S0_sub_le`: `≤ ρ` if all `|ζ_k| ≤ ρ`.
* `modelPoly ζ = ∏_k (z - ζ_k)`; `charpoly_S0`; `aeval_S0_modelPoly`: `∏_k (S_0 - ζ_k) = 0`.
* `exists_eigenbasis_S0`: for distinct `ζ_k`, a basis of unit eigenvectors.
* `exp_smul_S0`: if the `ζ_k` are distinct and `e^{sζ_k} = q(ζ_k)` for all `k`, then
  `e^{sS_0} = q(S_0)`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

/-- `tφ_k` lies in the span of `φ_j`, `j < k`, for every `k`: the matrix of `t` in the basis `φ` is
strictly upper triangular. -/
def IsStrictUpper (t : K →L[ℂ] K) (φ : OrthonormalBasis (Fin d) ℂ K) : Prop :=
  ∀ k, t (φ k) ∈ Submodule.span ℂ (φ '' Set.Iio k)

/-- A block has an orthonormal basis in which the matrix of `t` is strictly upper triangular. -/
theorem exists_isStrictUpper {t : K →L[ℂ] K} {e : K} (hb : IsBlock t e d) :
    ∃ φ : OrthonormalBasis (Fin d) ℂ K, IsStrictUpper t φ := by
  have : FiniteDimensional ℂ K := hb.finiteDimensional
  -- the chain in reverse order
  set f : Fin d → K := fun i => (t ^ ((Fin.rev i : Fin d) : ℕ)) e with hf
  have hfli : LinearIndependent ℂ f := hb.linearIndependent.comp _ Fin.rev_injective
  have hcard : finrank ℂ K = Fintype.card (Fin d) := by simp [hb.2.1]
  set φ := InnerProductSpace.gramSchmidtOrthonormalBasis hcard f with hφ
  have hφf : (φ : Fin d → K) = InnerProductSpace.gramSchmidtNormed ℂ f := by
    funext i
    refine InnerProductSpace.gramSchmidtOrthonormalBasis_apply hcard ?_
    exact (InnerProductSpace.gramSchmidtNormed_linearIndependent hfli).ne_zero i
  have hIio (k : Fin d) : Submodule.span ℂ (φ '' Set.Iio k) = Submodule.span ℂ (f '' Set.Iio k) := by
    rw [hφf, InnerProductSpace.span_gramSchmidtNormed, InnerProductSpace.span_gramSchmidt_Iio]
  have hIic (k : Fin d) : Submodule.span ℂ (φ '' Set.Iic k) = Submodule.span ℂ (f '' Set.Iic k) := by
    rw [hφf, InnerProductSpace.span_gramSchmidtNormed, InnerProductSpace.span_gramSchmidt_Iic]
  refine ⟨φ, fun k => ?_⟩
  have hk : φ k ∈ Submodule.span ℂ (f '' Set.Iic k) := by
    rw [← hIic]
    exact Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_Iic.2 le_rfl))
  rw [hIio]
  have hle : Submodule.span ℂ (f '' Set.Iic k) ≤
      (Submodule.span ℂ (f '' Set.Iio k)).comap (t : K →ₗ[ℂ] K) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hti : t (f i) = (t ^ ((Fin.rev i : Fin d) + 1 : ℕ)) e := by
      rw [pow_succ']; rfl
    change t (f i) ∈ Submodule.span ℂ (f '' Set.Iio k)
    rw [hti]
    by_cases h0 : (i : ℕ) = 0
    · rw [hb.pow_apply_eq_zero (by rw [Fin.val_rev]; omega)]
      exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨⟨(i : ℕ) - 1, by omega⟩, ?_, ?_⟩
      · have : i ≤ k := hi
        rw [Set.mem_Iio, Fin.lt_def]
        rw [Fin.le_def] at this
        simp only
        omega
      · simp only [hf, Fin.val_rev]
        congr 2
        omega
  exact hle hk

/-- The operator `S_0(ζ)` of Lemma 5.3 (`lem:model`), with `S_0φ_k = tφ_k + ζ_kφ_k`. -/
def S0 (t : K →L[ℂ] K) (φ : OrthonormalBasis (Fin d) ℂ K) (ζ : Fin d → ℂ) : K →L[ℂ] K :=
  t + ∑ k, ζ k • (innerSL ℂ (φ k)).smulRight (φ k)

variable (t : K →L[ℂ] K) (φ : OrthonormalBasis (Fin d) ℂ K) (ζ : Fin d → ℂ)

theorem S0_apply (x : K) : S0 t φ ζ x = t x + ∑ k, (ζ k * ⟪φ k, x⟫_ℂ) • φ k := by
  simp [S0, smul_smul]

/-- `S_0φ_k = tφ_k + ζ_kφ_k`. -/
theorem S0_apply_basis (k : Fin d) : S0 t φ ζ (φ k) = t (φ k) + ζ k • φ k := by
  rw [S0_apply]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    rw [φ.orthonormal.2 hj, mul_zero, zero_smul]
  · simp

@[simp] theorem S0_zero : S0 t φ 0 = t := by simp [S0]

theorem continuous_S0 : Continuous fun ζ : Fin d → ℂ => S0 t φ ζ := by
  unfold S0
  fun_prop

theorem norm_S0_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ k, ‖ζ k‖ ≤ ρ) : ‖S0 t φ ζ - t‖ ≤ ρ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hρ fun x => ?_
  have hx : (S0 t φ ζ - t) x = ∑ k, (ζ k * ⟪φ k, x⟫_ℂ) • φ k := by
    rw [sub_apply, S0_apply, add_sub_cancel_left]
  rw [hx]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← φ.sum_sq_norm_inner_right x, ← φ.sum_sq_norm_inner_right (∑ k, _), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [φ.orthonormal.inner_right_fintype, norm_mul, mul_pow]
  gcongr
  exact h k

/-- `‖S_0 - t‖ = max_k |ζ_k|`; the right side is the norm of `ζ` in `Fin d → ℂ`. -/
theorem norm_S0_sub : ‖S0 t φ ζ - t‖ = ‖ζ‖ := by
  refine le_antisymm (norm_S0_sub_le t φ ζ (norm_nonneg _) (norm_le_pi_norm ζ)) ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
  have h := (S0 t φ ζ - t).le_opNorm (φ k)
  rwa [sub_apply, S0_apply_basis, add_sub_cancel_left, norm_smul,
    φ.orthonormal.1 k, mul_one, mul_one] at h

/-- `χ_ζ(z) = ∏_k (z - ζ_k)`. -/
def modelPoly (ζ : Fin d → ℂ) : ℂ[X] := ∏ k, (X - C (ζ k))

theorem monic_modelPoly : (modelPoly ζ).Monic := monic_prod_X_sub_C _ _

theorem natDegree_modelPoly : (modelPoly ζ).natDegree = d := by
  simp [modelPoly, natDegree_finsetProd_X_sub_C_eq_card]

variable {t φ}

/-- The matrix of `S_0` in `φ` is upper triangular with the diagonal `ζ`; so `χ_ζ` is the
characteristic polynomial of `S_0`. -/
theorem charpoly_S0 [FiniteDimensional ℂ K] (ht : IsStrictUpper t φ) :
    (S0 t φ ζ : K →ₗ[ℂ] K).charpoly = modelPoly ζ := by
  have hz (i k : Fin d) (hik : k ≤ i) : ⟪φ i, t (φ k)⟫_ℂ = 0 := by
    have hle : Submodule.span ℂ (φ '' Set.Iio k) ≤ LinearMap.ker (innerSL ℂ (φ i)).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have : i ≠ j := (lt_of_lt_of_le hj hik).ne'
      simpa using φ.orthonormal.2 this
    simpa using hle (ht k)
  have hM (i k : Fin d) : LinearMap.toMatrix φ.toBasis φ.toBasis (S0 t φ ζ : K →ₗ[ℂ] K) i k =
      ⟪φ i, t (φ k)⟫_ℂ + ζ k * ⟪φ i, φ k⟫_ℂ := by
    rw [LinearMap.toMatrix_apply, φ.coe_toBasis_repr_apply, φ.repr_apply_apply, φ.coe_toBasis,
      ContinuousLinearMap.coe_coe, S0_apply_basis, inner_add_right, inner_smul_right]
  rw [← LinearMap.charpoly_toMatrix _ φ.toBasis, Matrix.charpoly_of_isUpperTriangular, modelPoly]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [hM, hz k k le_rfl]
    simp
  · intro i k hik
    have hik' : k < i := hik
    rw [hM, hz i k hik'.le, φ.orthonormal.2 hik'.ne', mul_zero, add_zero]

/-- A polynomial in a continuous linear map is the same as in the underlying linear map. -/
theorem coe_aeval_clm (A : K →L[ℂ] K) (p : ℂ[X]) :
    ((aeval A p : K →L[ℂ] K) : K →ₗ[ℂ] K) = aeval (A : K →ₗ[ℂ] K) p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, ← hp, ← hr]; rfl
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      ← ContinuousLinearMap.toLinearMap_pow]
    rfl

/-- `∏_k (S_0 - ζ_k) = 0`, for every `ζ`. -/
theorem aeval_S0_modelPoly (ht : IsStrictUpper t φ) : aeval (S0 t φ ζ) (modelPoly ζ) = 0 := by
  have : FiniteDimensional ℂ K := Module.Finite.of_basis φ.toBasis
  have h := LinearMap.aeval_self_charpoly (S0 t φ ζ : K →ₗ[ℂ] K)
  rw [charpoly_S0 ζ ht] at h
  apply ContinuousLinearMap.coe_injective
  rw [coe_aeval_clm, h]
  rfl

/-- If the `ζ_k` are distinct, then `K` has a basis of unit vectors `w_k` with `S_0w_k = ζ_kw_k`. -/
theorem exists_eigenbasis_S0 (ht : IsStrictUpper t φ) (hζ : Function.Injective ζ) :
    ∃ w : Basis (Fin d) ℂ K, (∀ k, ‖w k‖ = 1) ∧ ∀ k, S0 t φ ζ (w k) = ζ k • w k := by
  have : FiniteDimensional ℂ K := Module.Finite.of_basis φ.toBasis
  have hev (k : Fin d) : ∃ v : K, ‖v‖ = 1 ∧ S0 t φ ζ v = ζ k • v := by
    have h : Module.End.HasEigenvalue (S0 t φ ζ : K →ₗ[ℂ] K) (ζ k) := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_S0 ζ ht, modelPoly, IsRoot,
        eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv.2
    have hvS : S0 t φ ζ v = ζ k • v := hv.apply_eq_smul
    refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hv0]
    · rw [map_smul, hvS, smul_comm]
  choose v hv1 hv2 using hev
  have hli : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' (S0 t φ ζ : K →ₗ[ℂ] K) ζ hζ v fun k =>
      ⟨Module.End.mem_eigenspace_iff.2 (hv2 k), fun h => by simpa [h] using hv1 k⟩
  have hcard : Fintype.card (Fin d) = finrank ℂ K := by
    rw [finrank_eq_card_basis φ.toBasis]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hli hcard, ?_, ?_⟩ <;> intro k <;>
    simp [hv1, hv2]

/-- `Aw = μw` implies `e^A w = e^μ w`. -/
theorem exp_apply_of_eigenvector [CompleteSpace K] {A : K →L[ℂ] K} {μ : ℂ} {w : K}
    (h : A w = μ • w) : NormedSpace.exp A w = Complex.exp μ • w := by
  have hpow (n : ℕ) : (A ^ n) w = μ ^ n • w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', clm_mul_apply, ih, map_smul, h, smul_smul, pow_succ]
  have h0 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • A ^ n) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • A ^ n) w) (NormedSpace.exp A w) :=
    h0.mapL (ContinuousLinearMap.apply ℂ K w)
  have h2 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • μ ^ n) (NormedSpace.exp μ) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ
  have h3 := h2.smul_const w
  rw [Complex.exp_eq_exp_ℂ]
  refine h1.unique ?_
  convert h3 using 2 with n
  rw [smul_apply, hpow, smul_smul, smul_eq_mul]

/-- **Lemma 5.3** (`lem:model`), `h(S_0) = 0` for `h(z) = e^{sz} - q(z)`: if the `ζ_k` are distinct
and `e^{sζ_k} = q(ζ_k)` for all `k`, then `e^{sS_0} = q(S_0)`. -/
theorem exp_smul_S0 (ht : IsStrictUpper t φ) (hζ : Function.Injective ζ) {s : ℂ} {q : ℂ[X]}
    (h : ∀ k, Complex.exp (s * ζ k) = q.eval (ζ k)) :
    NormedSpace.exp (s • S0 t φ ζ) = aeval (S0 t φ ζ) q := by
  have : FiniteDimensional ℂ K := Module.Finite.of_basis φ.toBasis
  have : CompleteSpace K := FiniteDimensional.complete ℂ K
  obtain ⟨w, -, hw⟩ := exists_eigenbasis_S0 ζ ht hζ
  apply ContinuousLinearMap.coe_injective
  refine w.ext fun k => ?_
  have hs : (s • S0 t φ ζ) (w k) = (s * ζ k) • w k := by
    rw [smul_apply, hw, smul_smul]
  have hq : aeval (S0 t φ ζ) q (w k) = q.eval (ζ k) • w k :=
    (LinearMap.congr_fun (coe_aeval_clm (S0 t φ ζ) q) (w k)).trans
      (Module.End.aeval_apply_of_mem_apply_eq_smul (hw k))
  change NormedSpace.exp (s • S0 t φ ζ) (w k) = aeval (S0 t φ ζ) q (w k)
  rw [exp_apply_of_eigenvector hs, h, hq]

end TwoSided
