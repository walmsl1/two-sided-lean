import InvSubset.Blocks.MatrixNorm
import TwoSided.Conv.Model

/-!
# A balanced form on the model

Paper labels: `one:lem:modelform` (Lemma 5.8), `lem:model` (Lemma 5.3), `lem:hankel` (Lemma 2.3),
`subsec:conv-form` (Section 5.2).

Paper (`two_sided.tex`), Section 5.2:

> **Lemma 5.8.** Let `(K,t,e)` be a block of dimension `d`, let `β_K` be a bilinear form on `K` which
> is balanced for `t`, and let `φ_1, …, φ_d` be an orthonormal basis of `K` such that `tφ_k` lies in
> the span of `φ_1, …, φ_{k-1}` for every `k`. For `ζ = (ζ_1, …, ζ_d) ∈ ℂ^d` let `S_0(ζ)` be the
> operator on `K` with `S_0(ζ)φ_k = tφ_k + ζ_kφ_k` for every `k`. For every `ε_3 > 0` there is
> `ρ_* > 0` such that for every `ζ` with `max_k |ζ_k| ≤ ρ_*` there is a bilinear form `β̂` on `K` which
> is balanced for `S_0(ζ)` and satisfies `‖β̂ - β_K‖ ≤ ε_3`.

The route is the paper's: `β̂(S_0ⁱe, S_0ʲe) = ψ̂_{i+j}`, where `ψ̂` agrees with the symbol of `β_K` below
`d` and is continued by the recursion of `χ_ζ(z) = ∏_k (z - ζ_k)`; the estimate is by continuity at
`ζ = 0`. The paper says that `(S_0ⁱe)_{i<d}` is a basis for small `ζ`. Here this is the statement that
the operator `P_ζ` with `P_ζ tⁱe = S_0ⁱe` is invertible, which holds near `ζ = 0` since `P_0 = 1`; and
`β̂(x,y) = H_ζ(P_ζ⁻¹x, P_ζ⁻¹y)` with `H_ζ(tⁱe, tʲe) = ψ̂_{i+j}`.

Lean names.
* `contSymbol d α ψ`: the numbers `ψ̂`; `contSymbol_of_lt`, `contSymbol_add` (the recursion).
* `chainMap hb S`: the operator `P` with `P tⁱe = Sⁱe`, `i < d`.
* `modelFormCLM hb ψ S α`: `β̂` as a continuous bilinear map, for `S = S_0(ζ)` and the coefficients `α`
  of `χ_ζ`.
* `exists_modelForm`: Lemma 5.8.
-/

open Polynomial Module Filter Topology

noncomputable section

namespace TwoSided

open InvSubset

/-! ### The continued symbol -/

/-- The numbers `ψ̂_n`: `ψ̂_n = ψ_n` for `n < d` and `ψ̂_{j+d} = -Σ_{k<d} α_k ψ̂_{j+k}`. -/
def contSymbol (d : ℕ) (α ψ : ℕ → ℂ) : ℕ → ℂ
  | n => if _h : n < d then ψ n else -∑ k : Fin d, α k * contSymbol d α ψ (n - d + k)
  termination_by n => n
  decreasing_by omega

theorem contSymbol_of_lt {d n : ℕ} (α ψ : ℕ → ℂ) (h : n < d) : contSymbol d α ψ n = ψ n := by
  rw [contSymbol, dite_eq_left h]

theorem contSymbol_add (d : ℕ) (α ψ : ℕ → ℂ) (j : ℕ) :
    contSymbol d α ψ (j + d) = -∑ k : Fin d, α k * contSymbol d α ψ (j + k) := by
  rw [contSymbol, dite_eq_right (by omega), Nat.add_sub_cancel]

/-- For `α = 0` the symbol is continued by `0`. -/
theorem contSymbol_zero_of_le {d n : ℕ} (ψ : ℕ → ℂ) (h : d ≤ n) : contSymbol d 0 ψ n = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp [contSymbol_add]

theorem continuous_contSymbol {Z : Type*} [TopologicalSpace Z] (d : ℕ) {α : Z → ℕ → ℂ}
    (hα : ∀ k, Continuous fun z => α z k) (ψ : ℕ → ℂ) (n : ℕ) :
    Continuous fun z => contSymbol d (α z) ψ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < d
    · simp only [contSymbol_of_lt _ _ h]
      exact continuous_const
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
      simp only [contSymbol_add]
      exact (continuous_finsetSum _ fun (k : Fin d) _ =>
        (hα k).mul (ih (j + k) (Nat.add_lt_add_left k.2 j))).neg

/-- The coefficients of `∏_k (z - ζ_k)` depend continuously on `ζ`. -/
theorem continuous_coeff_modelPoly {d : ℕ} (n : ℕ) :
    Continuous fun ζ : Fin d → ℂ => (modelPoly ζ).coeff n := by
  unfold modelPoly
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on generalizing n with
  | empty => simpa using continuous_const
  | insert k s hk ih =>
    simp only [Finset.prod_insert hk, coeff_mul]
    refine continuous_finsetSum _ fun p _ => Continuous.mul ?_ (ih _)
    simp only [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> fun_prop

/-- For `ζ = 0` the lower coefficients of `χ_ζ(z) = z^d` vanish. -/
theorem coeff_modelPoly_zero {d k : ℕ} (h : k < d) : (modelPoly (0 : Fin d → ℂ)).coeff k = 0 := by
  simp [modelPoly, coeff_X_pow, h.ne]

/-- Continuity of a double sum of operators of rank one. Stated for a normed space `W`, because at the
pin the instance `ContinuousAdd (K →L[ℂ] K →L[ℂ] ℂ)` is not found; it is used with `W = K →L[ℂ] ℂ`. -/
theorem continuousAt_sum_smulRight {Z E W : Type*} [TopologicalSpace Z] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W] {d : ℕ} {z : Z}
    {c : Fin d → Fin d → Z → ℂ} {a : Fin d → Z → E →L[ℂ] ℂ} {b : Fin d → Z → W}
    (hc : ∀ i j, ContinuousAt (c i j) z) (ha : ∀ i, ContinuousAt (a i) z)
    (hb : ∀ j, ContinuousAt (b j) z) :
    ContinuousAt (fun z => ∑ i, ∑ j, c i j z • (a i z).smulRight (b j z)) z := by
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hc i j).smul ?_
  exact ((ContinuousLinearMap.smulRightL ℂ E W).continuous.continuousAt.comp (ha i)).clm_apply (hb j)

/-- Continuity at a point in terms of the norm; stated for a normed group for the same reason. -/
theorem eventually_norm_sub_lt {Z W : Type*} [TopologicalSpace Z] [NormedAddCommGroup W] {F : Z → W}
    {z : Z} (hF : ContinuousAt F z) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z' in 𝓝 z, ‖F z' - F z‖ < ε := by
  simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 hF ε hε

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {t : K →L[ℂ] K} {e : K} {d : ℕ}

/-! ### The operator that carries the chain of `t` to the chain of `S` -/

/-- The coordinate functional `ξ_i` of the basis `(tⁱe)`, as a continuous functional. -/
def coordCLM (hb : IsBlock t e d) (i : Fin d) : K →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (hb.powBasis.coord i)

theorem coordCLM_apply_pow (hb : IsBlock t e d) (i : Fin d) {j : ℕ} (hj : j < d) :
    coordCLM hb i ((t ^ j) e) = if j = i then 1 else 0 := by
  have h : (t ^ j) e = hb.powBasis ⟨j, hj⟩ := (hb.powBasis_apply ⟨j, hj⟩).symm
  rw [h, coordCLM, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply]
  simp only [Fin.ext_iff]

/-- The operator `P` on `K` with `P tⁱe = Sⁱe` for `i < d`. -/
def chainMap (hb : IsBlock t e d) (S : K →L[ℂ] K) : K →L[ℂ] K :=
  ∑ i : Fin d, (coordCLM hb i).smulRight ((S ^ (i : ℕ)) e)

theorem chainMap_apply_pow (hb : IsBlock t e d) (S : K →L[ℂ] K) {j : ℕ} (hj : j < d) :
    chainMap hb S ((t ^ j) e) = (S ^ j) e := by
  rw [chainMap, sum_apply, Finset.sum_eq_single ⟨j, hj⟩]
  · rw [ContinuousLinearMap.smulRight_apply, coordCLM_apply_pow hb _ hj, ite_eq_left rfl, one_smul]
  · intro i _ hi
    have : j ≠ i := fun h => hi (Fin.ext h.symm)
    rw [ContinuousLinearMap.smulRight_apply, coordCLM_apply_pow hb _ hj, ite_eq_right this, zero_smul]
  · simp

theorem chainMap_self (hb : IsBlock t e d) : chainMap hb t = 1 := by
  apply ContinuousLinearMap.coe_injective
  refine hb.powBasis.ext fun i => ?_
  rw [hb.powBasis_apply]
  exact chainMap_apply_pow hb t i.2

theorem continuous_chainMap (hb : IsBlock t e d) : Continuous (chainMap hb) := by
  unfold chainMap
  refine continuous_finsetSum _ fun i _ => ?_
  have h : Continuous fun S : K →L[ℂ] K => (S ^ (i : ℕ)) e :=
    (ContinuousLinearMap.apply ℂ K e).continuous.comp (continuous_pow _)
  exact (ContinuousLinearMap.smulRightL ℂ K K (coordCLM hb i)).continuous.comp h

/-! ### The form -/

/-- The form `β̂(x,y) = Σ_{i,j<d} ψ̂_{i+j} ξ_i(P⁻¹x) ξ_j(P⁻¹y)`, `P = chainMap hb S`. -/
def modelFormCLM (hb : IsBlock t e d) (ψ : ℕ → ℂ) (S : K →L[ℂ] K) (α : ℕ → ℂ) :
    K →L[ℂ] K →L[ℂ] ℂ :=
  ∑ i : Fin d, ∑ j : Fin d, contSymbol d α ψ (i + j) •
    ((coordCLM hb i).comp (Ring.inverse (chainMap hb S))).smulRight
      ((coordCLM hb j).comp (Ring.inverse (chainMap hb S)))

theorem ringInverse_chainMap_apply_pow (hb : IsBlock t e d) {S : K →L[ℂ] K}
    (hS : IsUnit (chainMap hb S)) {j : ℕ} (hj : j < d) :
    Ring.inverse (chainMap hb S) ((S ^ j) e) = (t ^ j) e := by
  rw [← chainMap_apply_pow hb S hj, ← clm_mul_apply,
    Ring.inverse_mul_cancel _ hS]
  rfl

theorem modelFormCLM_apply_pow_of_lt (hb : IsBlock t e d) (ψ α : ℕ → ℂ) {S : K →L[ℂ] K}
    (hS : IsUnit (chainMap hb S)) {i j : ℕ} (hi : i < d) (hj : j < d) :
    modelFormCLM hb ψ S α ((S ^ i) e) ((S ^ j) e) = contSymbol d α ψ (i + j) := by
  have h (i' j' : Fin d) : (contSymbol d α ψ (i' + j') •
      ((coordCLM hb i').comp (Ring.inverse (chainMap hb S))).smulRight
        ((coordCLM hb j').comp (Ring.inverse (chainMap hb S))) : K →L[ℂ] K →L[ℂ] ℂ)
        ((S ^ i) e) ((S ^ j) e) =
      if i = i' then (if j = j' then contSymbol d α ψ (i' + j') else 0) else 0 := by
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ringInverse_chainMap_apply_pow hb hS hi,
      ringInverse_chainMap_apply_pow hb hS hj, coordCLM_apply_pow hb _ hi,
      coordCLM_apply_pow hb _ hj]
    split_ifs <;> simp
  rw [modelFormCLM]
  simp only [sum_apply, h]
  rw [Finset.sum_eq_single ⟨i, hi⟩, Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro j' _ hj'
    have : j ≠ j' := fun h => hj' (Fin.ext h.symm)
    simp [this]
  · simp
  · intro i' _ hi'
    have : i ≠ i' := fun h => hi' (Fin.ext h.symm)
    simp [this]
  · simp

omit [FiniteDimensional ℂ K] in
/-- If `χ(S) = 0` for `χ = z^d + Σ_{k<d} α_k z^k`, the vectors `Sⁱe` satisfy the recursion of `ψ̂`. -/
theorem pow_add_apply_of_aeval_eq_zero {S : K →L[ℂ] K} {χ : ℂ[X]} (hχ : χ.Monic)
    (hd : χ.natDegree = d) (h0 : aeval S χ = 0) (j : ℕ) :
    (S ^ (j + d)) e = -∑ k : Fin d, χ.coeff k • (S ^ (j + k)) e := by
  have h1 : aeval S χ = S ^ d + ∑ k : Fin d, χ.coeff k • S ^ (k : ℕ) := by
    rw [aeval_eq_sum_range, hd, Finset.sum_range_succ, add_comm,
      Fin.sum_univ_eq_sum_range (fun k => χ.coeff k • S ^ k) d]
    congr 1
    rw [← hd, hχ.coeff_natDegree, one_smul]
  have h2 : S ^ (j + d) + ∑ k : Fin d, χ.coeff k • S ^ (j + k) = 0 := by
    have h3 : S ^ j * aeval S χ = 0 := by rw [h0, mul_zero]
    rw [h1, mul_add, ← pow_add, Finset.mul_sum] at h3
    rw [← h3]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, pow_add]
  have h4 := congrArg (fun A : K →L[ℂ] K => A e) h2
  simp only [add_apply, sum_apply,
    smul_apply, zero_apply] at h4
  exact eq_neg_of_add_eq_zero_left h4

/-- `β̂(Sⁱe, Sʲe) = ψ̂_{i+j}` for all `i, j ≥ 0`. -/
theorem modelFormCLM_apply_pow (hb : IsBlock t e d) (ψ : ℕ → ℂ) {S : K →L[ℂ] K} {χ : ℂ[X]}
    (hχ : χ.Monic) (hd : χ.natDegree = d) (h0 : aeval S χ = 0) (hS : IsUnit (chainMap hb S))
    (i j : ℕ) :
    modelFormCLM hb ψ S χ.coeff ((S ^ i) e) ((S ^ j) e) = contSymbol d χ.coeff ψ (i + j) := by
  induction i using Nat.strong_induction_on generalizing j with
  | _ i ihi =>
    by_cases hi : i < d
    · induction j using Nat.strong_induction_on with
      | _ j ihj =>
        by_cases hj : j < d
        · exact modelFormCLM_apply_pow_of_lt hb ψ _ hS hi hj
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hj)
          rw [pow_add_apply_of_aeval_eq_zero hχ hd h0, map_neg, map_sum, ← add_assoc,
            contSymbol_add]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, ihj _ (by omega), smul_eq_mul, add_assoc]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hi)
      rw [pow_add_apply_of_aeval_eq_zero hχ hd h0, map_neg, map_sum,
        neg_apply, sum_apply,
        show m + d + j = (m + j) + d by omega, contSymbol_add]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_apply, ihi _ (by omega), smul_eq_mul]
      congr 2
      omega

/-- `β̂` is balanced for `S`. -/
theorem modelFormCLM_balanced (hb : IsBlock t e d) (ψ : ℕ → ℂ) {S : K →L[ℂ] K} {χ : ℂ[X]}
    (hχ : χ.Monic) (hd : χ.natDegree = d) (h0 : aeval S χ = 0) (hS : IsUnit (chainMap hb S))
    (x y : K) :
    modelFormCLM hb ψ S χ.coeff (S x) y = modelFormCLM hb ψ S χ.coeff x (S y) := by
  set B := modelFormCLM hb ψ S χ.coeff with hB
  set P := chainMap hb S with hP
  have hsurj (x : K) : P (Ring.inverse P x) = x := by
    rw [← clm_mul_apply, Ring.mul_inverse_cancel _ hS]; rfl
  have h : ((ContinuousLinearMap.coeLM ℂ).comp (B : K →ₗ[ℂ] K →L[ℂ] ℂ)).compl₁₂
        ((S.comp P : K →L[ℂ] K) : K →ₗ[ℂ] K) (P : K →ₗ[ℂ] K) =
      ((ContinuousLinearMap.coeLM ℂ).comp (B : K →ₗ[ℂ] K →L[ℂ] ℂ)).compl₁₂
        (P : K →ₗ[ℂ] K) ((S.comp P : K →L[ℂ] K) : K →ₗ[ℂ] K) := by
    refine LinearMap.ext_basis hb.powBasis hb.powBasis fun i j => ?_
    rw [hb.powBasis_apply, hb.powBasis_apply]
    change B (S (P ((t ^ (i : ℕ)) e))) (P ((t ^ (j : ℕ)) e)) =
      B (P ((t ^ (i : ℕ)) e)) (S (P ((t ^ (j : ℕ)) e)))
    rw [hP, chainMap_apply_pow hb S i.2, chainMap_apply_pow hb S j.2,
      ← clm_mul_apply S, ← clm_mul_apply S,
      ← pow_succ', ← pow_succ', hB, modelFormCLM_apply_pow hb ψ hχ hd h0 hS,
      modelFormCLM_apply_pow hb ψ hχ hd h0 hS]
    congr 1
    omega
  have h2 : B (S (P (Ring.inverse P x))) (P (Ring.inverse P y)) =
      B (P (Ring.inverse P x)) (S (P (Ring.inverse P y))) :=
    LinearMap.congr_fun₂ h (Ring.inverse P x) (Ring.inverse P y)
  rwa [hsurj, hsurj] at h2

/-- **Lemma 5.8** (`one:lem:modelform`). -/
theorem exists_modelForm (hb : IsBlock t e d) {φ : OrthonormalBasis (Fin d) ℂ K}
    (ht : IsStrictUpper t φ) {β : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced β t) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ζ : Fin d → ℂ, (∀ k, ‖ζ k‖ ≤ ρ) →
      ∃ β' : K →ₗ[ℂ] K →ₗ[ℂ] ℂ, IsBalanced β' (S0 t φ ζ) ∧ formNorm (β' - β) ≤ ε := by
  set ψ := symbolOf β t e with hψ
  set F : (Fin d → ℂ) → (K →L[ℂ] K →L[ℂ] ℂ) :=
    fun ζ => modelFormCLM hb ψ (S0 t φ ζ) (modelPoly ζ).coeff with hF
  have hPc : Continuous fun ζ => chainMap hb (S0 t φ ζ) :=
    (continuous_chainMap hb).comp (continuous_S0 t φ)
  have hP0 : chainMap hb (S0 t φ 0) = 1 := by rw [S0_zero, chainMap_self]
  have hunit : ∀ᶠ ζ in 𝓝 (0 : Fin d → ℂ), IsUnit (chainMap hb (S0 t φ ζ)) := by
    refine hPc.continuousAt.eventually (Units.isOpen.mem_nhds ?_)
    change IsUnit (chainMap hb (S0 t φ 0))
    rw [hP0]
    exact isUnit_one
  have hinv : ContinuousAt (fun ζ => Ring.inverse (chainMap hb (S0 t φ ζ))) 0 := by
    have h1 : ContinuousAt Ring.inverse (chainMap hb (S0 t φ 0)) := by
      rw [hP0]
      exact NormedRing.inverse_continuousAt (1 : (K →L[ℂ] K)ˣ)
    exact ContinuousAt.comp (f := fun ζ => chainMap hb (S0 t φ ζ)) h1 hPc.continuousAt
  have hFc : ContinuousAt F 0 := by
    have hc (i : Fin d) : ContinuousAt
        (fun ζ => (coordCLM hb i).comp (Ring.inverse (chainMap hb (S0 t φ ζ)))) 0 :=
      continuousAt_const.clm_comp hinv
    exact continuousAt_sum_smulRight (fun i j =>
      (continuous_contSymbol d continuous_coeff_modelPoly ψ (i + j)).continuousAt) hc hc
  have hF0 (x y : K) : F 0 x y = β x y := by
    have h : (ContinuousLinearMap.coeLM ℂ).comp (F 0 : K →ₗ[ℂ] K →L[ℂ] ℂ) = β := by
      refine LinearMap.ext_basis hb.powBasis hb.powBasis fun i j => ?_
      rw [hb.powBasis_apply, hb.powBasis_apply, hβ.apply_pow_pow_eq_symbol]
      change F 0 ((t ^ (i : ℕ)) e) ((t ^ (j : ℕ)) e) = _
      have hu : IsUnit (chainMap hb t) := by rw [chainMap_self]; exact isUnit_one
      simp only [hF, S0_zero]
      rw [modelFormCLM_apply_pow_of_lt hb _ _ hu i.2 j.2]
      by_cases hij : (i : ℕ) + j < d
      · rw [contSymbol_of_lt _ _ hij]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hij)
        rw [hm, contSymbol_add, IsBalanced.symbolOf_eq_zero hb (by omega)]
        simp [coeff_modelPoly_zero]
    exact LinearMap.congr_fun₂ h x y
  have hnear : ∀ᶠ ζ in 𝓝 (0 : Fin d → ℂ), ‖F ζ - F 0‖ < ε :=
    eventually_norm_sub_lt (W := K →L[ℂ] K →L[ℂ] ℂ) (F := F) hFc hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hunit.and hnear)
  refine ⟨r / 2, by positivity, fun ζ hζ => ?_⟩
  obtain ⟨hu, hd⟩ := hball (y := ζ) (by
    rw [dist_zero_right]
    exact ((pi_norm_le_iff_of_nonneg (by positivity)).2 hζ).trans_lt (by linarith))
  refine ⟨(ContinuousLinearMap.coeLM ℂ).comp (F ζ : K →ₗ[ℂ] K →L[ℂ] ℂ), fun x y => ?_, ?_⟩
  · exact modelFormCLM_balanced hb ψ (monic_modelPoly ζ) (natDegree_modelPoly ζ)
      (aeval_S0_modelPoly ζ ht) hu x y
  · refine formNorm_le_of_bound _ hε.le fun x y => ?_
    have h1 : ((ContinuousLinearMap.coeLM ℂ).comp (F ζ : K →ₗ[ℂ] K →L[ℂ] ℂ) - β) x y =
        (F ζ - F 0) x y := by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, ← hF0 x y]
      rfl
    rw [h1]
    refine ((F ζ - F 0).le_opNorm₂ x y).trans ?_
    gcongr

end TwoSided
