/-
TwoSided/Conv/Step.lean — the exponential conversion step with a form: Steps 0 to 4 of the proofs of Theorem 5.6 and
Proposition 5.9, together.

Paper labels: `thm:expconv` (Theorem 5.6), `one:prop:convform` (Proposition 5.9), `def:expconv` (Definition 5.1),
`eq:q0` (5.6), `eq:rho0` (5.7), `eq:gamma` (5.8), `eq:S0` (5.9), `eq:nodesize` (5.10), `eq:Qnear` (5.11), `eq:epsE` (5.12),
`eq:Qnorm` (5.13), `eq:Qconv` (5.14), `eq:restr` (5.15), `eq:J` (5.16), `prop:expnil` (Proposition 5.5),
`one:lem:modelform` (Lemma 5.8), `lem:roots` (Lemma 5.2), `lem:model` (Lemma 5.3), `lem:lognil` (Lemma 5.4).

  Theorem 5.6. "Let (K,t,e) be a block with ‖t‖ ≤ 1, let q be a polynomial with q(0) ≠ 0, σ ∈ {1,−1}, η ∈ (0,1], and
  let c_0 ≥ 1 be an integer. Then there is an exponential conversion step for (K,t,e) with target q, sign σ, and
  tolerance η, whose integer c is at least c_0."

  Proposition 5.9. "Let (K,t,e), q, σ, η, and c_0 be as in Theorem 5.6, let β_K be a bilinear form on K which is
  balanced for t, and let ε_3 > 0. Then there are an exponential conversion step (E,S,v), J, c for (K,t,e) with target
  q, sign σ, and tolerance η, with c ≥ c_0, and a bilinear form β on E which is balanced for S, such that
     ‖β‖ ≤ ‖β_K‖ + ε_3,   |β(Ja,Ja') − β_K(a,a')| ≤ (ε_3 + (η/2)(‖β_K‖ + ε_3)) ‖a‖‖a'‖   (a,a' ∈ K)."

The parameters of the proof: M = max{1, ‖q(t)‖}, Λ_q = Σ_{k≥1} k|q_k|2^{k−1}, δ = min{1, η/(8M)},
ε_Q = η/(60κd(M+1)), ε_2 = 3κdε_Q = η/(20(M+1)); then c with ρ_0 = b/c small, (5.7); then
γ = min{ε_Q/2, η/4, η/(4ce^{3c})}, (5.8).

Lean names.
* `exists_isBlock_of_cyclic`, `exists_isBlock_cyclicSpan`: Step 3, `(E,S,v)` is a block; its dimension is the least `n`
  with `Q^n v = 0`, and it is at most `N` if `Q^N = 0`.
* `HoldsX.restrict`: (X1)–(X3) pass from `Q` on `H` to `S = Q|_E`, by (5.15).
* `exists_holdsX_of_near`: Steps 3 and 4, from `Q` and `ȷ` to `J` and (X1)–(X3) for `S = Q|_E`.
* `norm_coeff_zero_le`: (5.6). `norm_eval_sub_coeff_zero_le`: the estimate in (5.10).
* `nilpotent_estimates`: Step 2, the estimates (5.11) to (5.14).
* `exists_expconv_form`: Proposition 5.9.
-/
import TwoSided.Conv.ExpNil
import TwoSided.Conv.ModelForm
import TwoSided.Conv.Roots
import TwoSided.Tower.Defs
import InvSubset.IH.ConvStep

open Polynomial ContinuousLinearMap NormedSpace Module

noncomputable section

namespace TwoSided

open InvSubset InvSubset.ConvStep

/-! ### Step 3: the block -/

section Block

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If `S^N = 0` and `v ≠ 0` is cyclic for `S`, then `(H,S,v)` is a block; its dimension is the least `n` with
`S^n v = 0`. -/
theorem exists_isBlock_of_cyclic {S : H →L[ℂ] H} {v : H} (hv : v ≠ 0) {N : ℕ} (h0 : S ^ N = 0)
    (hspan : cyclicSpan S v = ⊤) : ∃ n ≤ N, IsBlock S v n := by
  classical
  have hex : ∃ n, (S ^ n) v = 0 := ⟨N, by rw [h0]; rfl⟩
  set n := Nat.find hex with hn
  have hnv : (S ^ n) v = 0 := Nat.find_spec hex
  have hn1 : 1 ≤ n := by
    by_contra h
    have h2 : n = 0 := by omega
    rw [h2] at hnv
    exact hv (by simpa using hnv)
  have hlast : (S ^ (n - 1)) v ≠ 0 := Nat.find_min hex (by omega)
  have hz (m : ℕ) (hm : n ≤ m) : (S ^ m) v = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_add, clm_mul_apply, hnv, map_zero]
  have hSn : S ^ n = 0 := by
    have hle : cyclicSpan S v ≤ LinearMap.ker ((S ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      change (S ^ n) ((S ^ j) v) = 0
      rw [← clm_mul_apply, ← pow_add]
      exact hz _ (by omega)
    ext x
    exact hle (hspan ▸ Submodule.mem_top : x ∈ cyclicSpan S v)
  have hspan' : Submodule.span ℂ (Set.range fun i : Fin n => (S ^ (i : ℕ)) v) = ⊤ := by
    rw [eq_top_iff, ← hspan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    by_cases hj : j < n
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · simp only [hz j (not_lt.1 hj)]
      exact Submodule.zero_mem _
  refine ⟨n, Nat.find_min' hex (by rw [h0]; rfl), hn1, ?_, hSn, hspan'⟩
  rw [finrank_eq_card_basis (Basis.mk (linearIndependent_pow_apply hSn hlast) hspan'.ge),
    Fintype.card_fin]

/-- **Step 3**: `(E,S,v)` with `E = span{Q^j v}` and `S = Q|_E` is a block if `Q^N = 0` and `v ≠ 0`, of dimension at
most `N`. (`isBlock_cyclicSpan` of the first paper's project asks for `Q^{N−1}v ≠ 0`.) -/
theorem exists_isBlock_cyclicSpan {Q : H →L[ℂ] H} {v : H} (hv : v ≠ 0) {N : ℕ} (h0 : Q ^ N = 0) :
    ∃ n ≤ N, IsBlock (Q.restrict (map_mem_cyclicSpan (Q := Q) (v := v)))
      (⟨v, self_mem_cyclicSpan⟩ : cyclicSpan Q v) n := by
  set S := Q.restrict (map_mem_cyclicSpan (Q := Q) (v := v)) with hS
  have hc (n : ℕ) (x : cyclicSpan Q v) : ((S ^ n) x : H) = (Q ^ n) (x : H) := coe_restrict_pow _ n x
  refine exists_isBlock_of_cyclic (fun h => hv (congrArg Subtype.val h)) ?_ ?_
  · ext x
    rw [hc, h0]; rfl
  · apply Submodule.map_injective_of_injective (cyclicSpan Q v).injective_subtype
    rw [Submodule.map_top, Submodule.range_subtype]
    change Submodule.map (cyclicSpan Q v).subtype (Submodule.span ℂ (Set.range _)) =
      Submodule.span ℂ (Set.range _)
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg _ (congrArg _ (funext fun j => hc j _))

end Block

/-! ### Steps 3 and 4: from `Q` and `ȷ` to `(E,S,v)` and `J` -/

section Restrict

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Q : H →L[ℂ] H}
  {E : Submodule ℂ H} [CompleteSpace E]

/-- (X1)–(X3) pass from `Q` on `H` to `S = Q|_E`, if the isometry maps into the invariant subspace `E`; by (5.15). -/
theorem HoldsX.restrict {t : K →L[ℂ] K} {J : K →ₗᵢ[ℂ] E} {q : ℂ[X]} {σ : ℤ} {c : ℕ} {η : ℝ}
    (hE : ∀ x ∈ E, Q x ∈ E) (h : HoldsX t Q (E.subtypeₗᵢ.comp J) q σ c η) :
    HoldsX t (Q.restrict hE) J q σ c η := by
  have hJ : (E.subtypeₗᵢ.comp J).toContinuousLinearMap = E.subtypeL ∘L J.toContinuousLinearMap :=
    rfl
  have hPJ : J.toContinuousLinearMap = E.orthogonalProjectionOnto ∘L
      (E.subtypeₗᵢ.comp J).toContinuousLinearMap := by
    rw [hJ, ← ContinuousLinearMap.comp_assoc, orthogonalProjectionOnto_comp_subtypeL]; rfl
  have hadj : adjoint (E.subtypeₗᵢ.comp J).toContinuousLinearMap ∘L E.subtypeL =
      adjoint J.toContinuousLinearMap := by
    rw [hJ, adjoint_comp, Submodule.adjoint_subtypeL, ContinuousLinearMap.comp_assoc,
      orthogonalProjectionOnto_comp_subtypeL]
    rfl
  -- one estimate for the two norms in (X2)
  have hX2 (B : H →L[ℂ] H) (T : K →L[ℂ] K) :
      ‖(E.orthogonalProjectionOnto ∘L B ∘L E.subtypeL) ∘L J.toContinuousLinearMap -
          J.toContinuousLinearMap ∘L T‖ ≤
        ‖B ∘L (E.subtypeₗᵢ.comp J).toContinuousLinearMap -
          (E.subtypeₗᵢ.comp J).toContinuousLinearMap ∘L T‖ := by
    refine le_of_eq_of_le (congrArg norm ?_) (norm_proj_comp_le (E := E) _)
    rw [comp_sub, ← ContinuousLinearMap.comp_assoc _ _ T, ← hPJ, hJ]
    rfl
  have hs : ((σ * c : ℤ) : ℂ) • Q.restrict hE =
      (((σ * c : ℤ) : ℂ) • Q).restrict fun x hx => E.smul_mem _ (hE x hx) := smul_restrict hE _
  refine ⟨h.c_pos, ?_, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq_of_le (congrArg norm ?_)
      ((norm_proj_comp_le (E := E) _).trans (norm_comp_subtypeL_le (E := E) _))) h.X1
    have hQ : Q.restrict hE = E.orthogonalProjectionOnto ∘L Q ∘L E.subtypeL := by
      ext x
      exact (congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        (Q.restrict hE x))).symm
    rw [ContinuousLinearMap.sub_comp, comp_sub, hQ]
    congr 1
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hadj]
    exact congrArg (fun A : K →L[ℂ] E => A ∘L t ∘L adjoint J.toContinuousLinearMap) hPJ
  · rw [hs, exp_restrict_eq]
    exact (hX2 _ _).trans h.X2_fwd
  · rw [hs, adjoint_exp_restrict]
    exact (hX2 _ _).trans h.X2_adj
  · rw [hs]
    exact (norm_exp_restrict_le _).trans h.X3

end Restrict

section Near

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {t : K →L[ℂ] K} {e : K} {d : ℕ}

/-- `κ ≥ 1` for a block with `‖t‖ ≤ 1` and `‖e‖ = 1`. -/
theorem one_le_kappa (hb : IsBlock t e d) (he : ‖e‖ = 1) (ht : ‖t‖ ≤ 1) : 1 ≤ hb.kappa := by
  have h1 : ‖(1 : K →L[ℂ] K)‖ ≤ hb.kappa * 1 := hb.opNorm_le_kappa_mul 1 fun i => by
    rw [clm_one_apply]
    calc ‖(t ^ (i : ℕ)) e‖ ≤ ‖t ^ (i : ℕ)‖ * ‖e‖ := le_opNorm _ _
      _ ≤ 1 * 1 := by
          rw [he]
          gcongr
          rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
          · rw [h, pow_zero]; exact norm_id_le
          · exact (norm_pow_le' t h).trans (pow_le_one₀ (norm_nonneg _) ht)
      _ = 1 := one_mul 1
  have h2 := (1 : K →L[ℂ] K).le_opNorm e
  rw [clm_one_apply, he] at h2
  linarith

/-- `(1+ε)^j ≤ 3` if `jε ≤ 1`. -/
theorem one_add_pow_le_three {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} (h : j * ε ≤ 1) : (1 + ε) ^ j ≤ 3 := by
  calc (1 + ε) ^ j ≤ Real.exp ε ^ j :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) j
    _ = Real.exp (j * ε) := (Real.exp_nat_mul ε j).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 h
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

omit [FiniteDimensional ℂ H] in
/-- The estimate before (5.16): if `‖Q − ȷtȷ*‖ ≤ ε` and `dε ≤ 1`, then `‖Q^i ȷe − ȷt^i e‖ ≤ 3dε` for `i ≤ d`. -/
theorem norm_pow_apply_sub_le [CompleteSpace H] (he : ‖e‖ = 1) (ht : ‖t‖ ≤ 1) {Q : H →L[ℂ] H}
    (j : K →ₗᵢ[ℂ] H) {ε : ℝ} (hε0 : 0 ≤ ε) (hdε : d * ε ≤ 1)
    (hQ : ‖Q - j.toContinuousLinearMap ∘L t ∘L adjoint j.toContinuousLinearMap‖ ≤ ε) {i : ℕ}
    (hi : i ≤ d) : ‖(Q ^ i) (j e) - j ((t ^ i) e)‖ ≤ 3 * d * ε := by
  set T := conjHom j t with hT
  have hTn : ‖T‖ ≤ 1 := (norm_conjHom_le j t).trans ht
  have hQT : ‖Q - T‖ ≤ ε := hQ
  have hQ1 : ‖Q‖ ≤ 1 + ε := by
    have := norm_le_norm_add_norm_sub' Q T
    linarith
  have hTpow : (T ^ i) (j e) = j ((t ^ i) e) := by
    have h1 := comp_pow_eq (A := t) (B := T) (D := j.toContinuousLinearMap) (conjHom_comp j t).symm i
    exact (congrArg (fun A : K →L[ℂ] H => A e) h1).symm
  have hi' : (i : ℝ) ≤ d := by exact_mod_cast hi
  have h1 := norm_pow_sub_pow_le hQ1 (hTn.trans (by linarith : (1 : ℝ) ≤ 1 + ε)) i
  have h2 : (1 + ε) ^ (i - 1) ≤ 3 := by
    refine one_add_pow_le_three hε0 ?_
    have h3 : ((i - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : i - 1 ≤ d)
    exact (mul_le_mul_of_nonneg_right h3 hε0).trans hdε
  have h3 := (Q ^ i - T ^ i).le_opNorm (j e)
  rw [sub_apply, hTpow, LinearIsometry.norm_map, he, mul_one] at h3
  calc _ ≤ i * (1 + ε) ^ (i - 1) * ‖Q - T‖ := h3.trans h1
    _ ≤ d * 3 * ε := by gcongr
    _ = _ := by ring

/-- The relations between `ε_Q` and `ε_2 = 3κdε_Q = η/(20(M+1))`. -/
theorem eps_two_bounds {κ d M η : ℝ} (hκ : 1 ≤ κ) (hd : 1 ≤ d) (hM : 1 ≤ M) (hη : 0 < η) :
    let ε := η / (60 * κ * d * (M + 1))
    0 < ε ∧ ε ≤ d * ε ∧ d * ε ≤ 2 * κ * (3 / 2 * d * ε) ∧
      2 * κ * (3 / 2 * d * ε) * (M + 1) = η / 20 ∧ 2 * κ * (3 / 2 * d * ε) ≤ η / 40 := by
  intro ε
  have hε : 0 < ε := by positivity
  have h1 : 2 * κ * (3 / 2 * d * ε) * (M + 1) = η / 20 := by simp only [ε]; field_simp; ring
  have h2 : 0 ≤ d * ε := by positivity
  have h3 : 0 ≤ 2 * κ * (3 / 2 * d * ε) := by positivity
  exact ⟨hε, le_mul_of_one_le_left hε.le hd, by nlinarith, h1, by nlinarith⟩

omit [FiniteDimensional ℂ K] [FiniteDimensional ℂ H] in
/-- **Step 4**, (X1)–(X3) for `(Q, J)` on `H`, if `‖J − ȷ‖ ≤ r`, `ε + 2r ≤ η` and `r(2M+1) ≤ η/2`. -/
theorem holdsX_of_isometry [CompleteSpace K] [CompleteSpace H] (ht : ‖t‖ ≤ 1) {q : ℂ[X]} {σ : ℤ}
    {c : ℕ} (hc : 1 ≤ c) {η ε r : ℝ} (hη1 : η ≤ 1) {Q : H →L[ℂ] H} (J j : K →ₗᵢ[ℂ] H)
    (hJ : ‖J.toContinuousLinearMap - j.toContinuousLinearMap‖ ≤ r) (h1 : ε + 2 * r ≤ η)
    (h2 : r * (2 * max 1 ‖aeval t q‖ + 1) ≤ η / 2)
    (hQ : ‖Q - j.toContinuousLinearMap ∘L t ∘L adjoint j.toContinuousLinearMap‖ ≤ ε)
    (hQe : ‖exp (((σ * c : ℤ) : ℂ) • Q)‖ ≤ max 1 ‖aeval t q‖ + η)
    (hfwd : ‖exp (((σ * c : ℤ) : ℂ) • Q) ∘L j.toContinuousLinearMap -
      j.toContinuousLinearMap ∘L aeval t q‖ ≤ η / 2)
    (hadj : ‖adjoint (exp (((σ * c : ℤ) : ℂ) • Q)) ∘L j.toContinuousLinearMap -
      j.toContinuousLinearMap ∘L adjoint (aeval t q)‖ ≤ η / 2) :
    HoldsX t Q J q σ c η := by
  have hqM : ‖aeval t q‖ ≤ max 1 ‖aeval t q‖ := le_max_right _ _
  have hqM' : ‖adjoint (aeval t q)‖ ≤ max 1 ‖aeval t q‖ := by rwa [adjoint.norm_map]
  have hr0 : 0 ≤ r := le_trans (norm_nonneg (J.toContinuousLinearMap - j.toContinuousLinearMap)) hJ
  have hnum : 0 + (max 1 ‖aeval t q‖ + η) * r + η / 2 + r * max 1 ‖aeval t q‖ ≤ η := by
    have := mul_le_mul_of_nonneg_right hη1 hr0
    linarith
  -- one estimate for the two norms in (X2)
  have hX2 (B : H →L[ℂ] H) (T : K →L[ℂ] K) (hB : ‖B‖ ≤ max 1 ‖aeval t q‖ + η)
      (hBT : ‖B ∘L j.toContinuousLinearMap - j.toContinuousLinearMap ∘L T‖ ≤ η / 2)
      (hT : ‖T‖ ≤ max 1 ‖aeval t q‖) :
      ‖B ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T‖ ≤ η := by
    have h0 : ‖B - B‖ ≤ 0 := by rw [sub_self, norm_zero]
    exact (norm_comp_sub_comp_le (A := B) (A' := B) (T := T) J j (a := 0) (b := η / 2)
      (m := max 1 ‖aeval t q‖ + η) (r := r) (s := max 1 ‖aeval t q‖) h0 hB hJ hBT hT).trans hnum
  have hQe' : ‖adjoint (exp (((σ * c : ℤ) : ℂ) • Q))‖ ≤ max 1 ‖aeval t q‖ + η := by
    rw [adjoint.norm_map]; exact hQe
  have h4 := hX2 (exp (((σ * c : ℤ) : ℂ) • Q)) (aeval t q) hQe hfwd hqM
  have h5 := hX2 (adjoint (exp (((σ * c : ℤ) : ℂ) • Q))) (adjoint (aeval t q)) hQe' hadj hqM'
  refine ⟨hc, ?_, h4, h5, hQe⟩
  have h0 : ‖Q - Q‖ ≤ 0 := by rw [sub_self, norm_zero]
  have h3 := norm_sub_comp_adjoint_le J j h0 hJ hQ ht
  linarith

/-- **Steps 3 and 4** of the proof of Theorem 5.6, from `Q` and `ȷ` to `S = Q|_E` and `J`, for any invariant subspace
`E` that contains the vectors `Q^j ȷe`, such as their span: the hypotheses are the conclusions (5.11), (5.13), (5.14) of Step 2, with `M = max{1,‖q(t)‖}`, `ε_Q = η/(60κd(M+1))`. The estimate for
`J − ȷ` is (5.16) with `5ε_2 ≤ η/4`. -/
theorem exists_holdsX_of_near (hb : IsBlock t e d) (he : ‖e‖ = 1) (ht : ‖t‖ ≤ 1) {q : ℂ[X]} {σ : ℤ}
    {c : ℕ} (hc : 1 ≤ c) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {Q : H →L[ℂ] H}
    (j : K →ₗᵢ[ℂ] H) {E : Submodule ℂ H} (hE : ∀ x ∈ E, Q x ∈ E) (hmem : ∀ i : ℕ, (Q ^ i) (j e) ∈ E)
    (hQ : ‖Q - j.toContinuousLinearMap ∘L t ∘L adjoint j.toContinuousLinearMap‖ ≤
      η / (60 * hb.kappa * d * (max 1 ‖aeval t q‖ + 1)))
    (hQe : ‖exp (((σ * c : ℤ) : ℂ) • Q)‖ ≤ max 1 ‖aeval t q‖ + η)
    (hfwd : ‖exp (((σ * c : ℤ) : ℂ) • Q) ∘L j.toContinuousLinearMap -
      j.toContinuousLinearMap ∘L aeval t q‖ ≤ η / 2)
    (hadj : ‖adjoint (exp (((σ * c : ℤ) : ℂ) • Q)) ∘L j.toContinuousLinearMap -
      j.toContinuousLinearMap ∘L adjoint (aeval t q)‖ ≤ η / 2) :
    ∃ J : K →ₗᵢ[ℂ] E, HoldsX t (Q.restrict hE) J q σ c η ∧
      ‖(E.subtypeₗᵢ.comp J).toContinuousLinearMap - j.toContinuousLinearMap‖ ≤ η / 4 := by
  have hM1 : 1 ≤ max 1 ‖aeval t q‖ := le_max_left _ _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hb.1
  obtain ⟨hε0, hεd, hdε, hε₂M, hε₂⟩ := eps_two_bounds (one_le_kappa hb he ht) hd1 hM1 hη0
  generalize η / (60 * hb.kappa * d * (max 1 ‖aeval t q‖ + 1)) = εQ at hQ hε0 hεd hdε hε₂M hε₂
  have hnear (i : Fin d) : ‖(Q ^ (i : ℕ)) (j e) - j ((t ^ (i : ℕ)) e)‖ ≤ 2 * (3 / 2 * d * εQ) :=
    (norm_pow_apply_sub_le he ht j hε0.le (by linarith) hQ i.2.le).trans_eq (by ring)
  -- (5.16)
  obtain ⟨J, hJ⟩ := exists_isometry_into (E := E) hb j (ε₁ := 3 / 2 * d * εQ)
    (w := fun i => ⟨(Q ^ (i : ℕ)) (j e), hmem i⟩) hnear rfl (by linarith)
  generalize 2 * hb.kappa * (3 / 2 * d * εQ) = ε₂ at hdε hε₂M hε₂ hJ
  exact ⟨J, HoldsX.restrict hE (holdsX_of_isometry ht hc hη1 _ j hJ (by linarith) (by linarith) hQ
    hQe hfwd hadj), hJ.trans (by linarith)⟩

end Near

/-! ### Two estimates for the target -/

section Target

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ}

/-- **(5.6)**: `|q(0)| ≤ ‖q(t)‖`, because `q(0)` is an eigenvalue of `q(t)`. -/
theorem norm_coeff_zero_le (hb : IsBlock t e d) (q : ℂ[X]) : ‖q.coeff 0‖ ≤ ‖aeval t q‖ := by
  set u := (t ^ (d - 1)) e with hu
  have hd := hb.1
  have hu0 : u ≠ 0 := hb.linearIndependent.ne_zero (⟨d - 1, by omega⟩ : Fin d)
  have htu : t u = (0 : ℂ) • u := by
    rw [zero_smul, hu, ← clm_mul_apply, ← pow_succ', Nat.sub_add_cancel hd, hb.2.2.1]; rfl
  have hq : aeval t q u = q.eval 0 • u :=
    (LinearMap.congr_fun (coe_aeval_clm t q) u).trans
      (Module.End.aeval_apply_of_mem_apply_eq_smul htu)
  have h := (aeval t q).le_opNorm u
  rw [hq, norm_smul, ← coeff_zero_eq_eval_zero] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.2 hu0)

/-- `|q(ζ) − q(0)| ≤ |q|₁ρ` if `|ζ| ≤ ρ ≤ 1`; this is what (5.10) uses. -/
theorem norm_eval_sub_coeff_zero_le (q : ℂ[X]) {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hρ : ρ ≤ 1) :
    ‖q.eval z - q.coeff 0‖ ≤ l1 q * ρ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hz
  have h1 : q.eval z - q.coeff 0 = ∑ k ∈ q.support, q.coeff k * (z ^ k - 0 ^ k) := by
    rw [coeff_zero_eq_eval_zero, eval_eq_sum, eval_eq_sum, sum_def, sum_def,
      ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [h1, l1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  gcongr
  cases k with
  | zero => simpa using hρ0
  | succ k =>
    rw [zero_pow k.succ_ne_zero, sub_zero, norm_pow]
    calc ‖z‖ ^ (k + 1) ≤ ρ ^ (k + 1) := by gcongr
      _ ≤ ρ := pow_le_of_le_one hρ0 hρ k.succ_ne_zero

end Target

/-! ### Step 2: the nilpotent operator -/

/-- The numbers in (5.13): `e^δ(M+x) ≤ M + η/2` if `δM ≤ η/8`, `3x ≤ η/4` and `δ ≤ 1`. -/
theorem exp_mul_add_le {δ M x η : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδM : δ * M ≤ η / 8) (hx : 0 ≤ x)
    (hxη : 3 * x ≤ η / 4) : Real.exp δ * (M + x) ≤ M + η / 2 := by
  have h1 : Real.exp δ ≤ 1 + 2 * δ := by
    have h3 := Real.abs_exp_sub_one_le (x := δ) (by rwa [abs_of_nonneg hδ0])
    rw [abs_of_nonneg hδ0] at h3
    linarith [le_abs_self (Real.exp δ - 1)]
  by_cases hM : 0 ≤ M + x
  · have h2 := mul_le_mul_of_nonneg_right h1 hM
    have h3 := mul_le_mul_of_nonneg_right hδ1 hx
    linarith
  · have h2 := mul_le_mul_of_nonpos_right (Real.one_le_exp hδ0) (not_le.1 hM).le
    linarith

section Nilpotent

variable {K G : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- `ȷtȷ* = t ⊕ 0` for the inclusion `ȷ` of the first summand. -/
theorem inl_comp_comp_adjoint (t : K →L[ℂ] K) :
    (inlₗᵢ K G).toContinuousLinearMap ∘L t ∘L adjoint (inlₗᵢ K G).toContinuousLinearMap =
      sumOp t 0 := by
  ext1 z
  have h1 : adjoint (inlₗᵢ K G).toContinuousLinearMap z = z.fst := by
    refine ext_inner_right ℂ fun a => ?_
    rw [adjoint_inner_left]
    change inner ℂ z (WithLp.toLp 2 (a, (0 : G))) = _
    rw [WithLp.prod_inner_apply]
    change inner ℂ z.fst a + inner ℂ z.snd (0 : G) = _
    rw [inner_zero_right, add_zero]
  change inlₗᵢ K G (t (adjoint (inlₗᵢ K G).toContinuousLinearMap z)) = _
  rw [h1]; rfl

omit [FiniteDimensional ℂ K] [FiniteDimensional ℂ G] in
/-- If `Bȷ = ȷT`, then `‖Aȷ − ȷT'‖ ≤ ‖A − B‖ + ‖T − T'‖`. -/
theorem norm_comp_sub_comp_le_of_eq {A B : G →L[ℂ] G} {T T' : K →L[ℂ] K} (j : K →ₗᵢ[ℂ] G)
    (hB : B ∘L j.toContinuousLinearMap = j.toContinuousLinearMap ∘L T) {a b : ℝ} (hA : ‖A - B‖ ≤ a)
    (hT : ‖T - T'‖ ≤ b) :
    ‖A ∘L j.toContinuousLinearMap - j.toContinuousLinearMap ∘L T'‖ ≤ a + b := by
  refine opNorm_le_bound _ (add_nonneg (le_trans (norm_nonneg (A - B)) hA)
    (le_trans (norm_nonneg (T - T')) hT)) fun x => ?_
  have h1 : (A ∘L j.toContinuousLinearMap - j.toContinuousLinearMap ∘L T') x =
      (A - B) (j x) + j ((T - T') x) := by
    have h2 : B (j x) = j (T x) := congrArg (fun C : K →L[ℂ] G => C x) hB
    rw [sub_apply, sub_apply, sub_apply, h2, map_sub]
    change A (j x) - j (T' x) = _
    abel
  have h3 := (A - B).le_of_opNorm_le hA (j x)
  have h4 := (T - T').le_of_opNorm_le hT x
  rw [LinearIsometry.norm_map] at h3
  rw [h1, add_mul]
  refine (norm_add_le _ _).trans (add_le_add h3 ?_)
  rwa [LinearIsometry.norm_map]

omit [FiniteDimensional ℂ K] [FiniteDimensional ℂ G] in
/-- One estimate for the two norms in (5.14): `‖Aȷ − ȷT'‖ ≤ ‖A − T ⊕ D‖ + ‖T − T'‖`. -/
theorem norm_comp_inl_sub_le {A : WithLp 2 (K × G) →L[ℂ] WithLp 2 (K × G)} {T T' : K →L[ℂ] K}
    {D : G →L[ℂ] G} {a b : ℝ} (hA : ‖A - sumOp T D‖ ≤ a) (hT : ‖T - T'‖ ≤ b) :
    ‖A ∘L (inlₗᵢ K G).toContinuousLinearMap - (inlₗᵢ K G).toContinuousLinearMap ∘L T'‖ ≤ a + b := by
  refine norm_comp_sub_comp_le_of_eq (inlₗᵢ K G) ?_ hA hT
  ext1 x
  change WithLp.toLp 2 (T x, D 0) = WithLp.toLp 2 (T x, 0)
  rw [map_zero]

/-- **Step 2**: (5.11) to (5.14), for an operator `Q` within `γ` of `S_1 = S_0 ⊕ Y`. -/
theorem nilpotent_estimates {t S₀ : K →L[ℂ] K} {Y : G →L[ℂ] G}
    {Q : WithLp 2 (K × G) →L[ℂ] WithLp 2 (K × G)} {q : ℂ[X]} {s : ℂ} {c M η γ ρ₀ b : ℝ}
    (ht : ‖t‖ ≤ 1) (hqM : ‖aeval t q‖ ≤ M) (hs : ‖s‖ = c) (hρ1 : ρ₀ ≤ 1) (hγη : γ ≤ η / 4)
    (hη1 : η ≤ 1) (hγc : γ * (c * Real.exp (c * (2 + 1))) ≤ η / 4) (hb : b ≤ η / 4)
    (hS₀t : ‖S₀ - t‖ ≤ ρ₀) (hS₀e : exp (s • S₀) = aeval S₀ q) (hqS₀ : ‖aeval S₀ q - aeval t q‖ ≤ b)
    (hY : ‖Y‖ ≤ ρ₀) (hYM : ‖exp (s • Y)‖ ≤ M + 3 * η / 4) (hQS : ‖Q - sumOp S₀ Y‖ ≤ γ) :
    ‖Q - (inlₗᵢ K G).toContinuousLinearMap ∘L t ∘L adjoint (inlₗᵢ K G).toContinuousLinearMap‖ ≤
        γ + ρ₀ ∧
      ‖exp (s • Q)‖ ≤ M + η ∧
      ‖exp (s • Q) ∘L (inlₗᵢ K G).toContinuousLinearMap -
        (inlₗᵢ K G).toContinuousLinearMap ∘L aeval t q‖ ≤ η / 2 ∧
      ‖adjoint (exp (s • Q)) ∘L (inlₗᵢ K G).toContinuousLinearMap -
        (inlₗᵢ K G).toContinuousLinearMap ∘L adjoint (aeval t q)‖ ≤ η / 2 := by
  have hρ0 : 0 ≤ ρ₀ := le_trans (norm_nonneg (S₀ - t)) hS₀t
  have hγ0 : 0 ≤ γ := le_trans (norm_nonneg (Q - sumOp S₀ Y)) hQS
  have hS₀n : ‖S₀‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' S₀ t
    linarith
  -- (5.12)
  have hSe : exp (s • sumOp S₀ Y) = sumOp (aeval S₀ q) (exp (s • Y)) := by
    rw [smul_sumOp, exp_sumOp, hS₀e]
  have hQe : ‖exp (s • Q) - sumOp (aeval S₀ q) (exp (s • Y))‖ ≤ η / 4 := by
    have hS₁n : ‖sumOp S₀ Y‖ ≤ 2 := norm_sumOp_le hS₀n (by linarith)
    have hSQ : ‖sumOp S₀ Y - Q‖ ≤ γ := by rwa [norm_sub_rev]
    have hγ1 : γ ≤ 1 := by linarith
    have h1 := norm_exp_smul_sub_le hs hS₁n hSQ hγ1
    rw [hSe, norm_sub_rev] at h1
    exact h1.trans hγc
  refine ⟨?_, ?_, (norm_comp_inl_sub_le hQe hqS₀).trans (by linarith), ?_⟩
  · -- (5.11)
    have h1 : sumOp S₀ Y - sumOp t 0 = sumOp (S₀ - t) Y := by
      ext1 z
      refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
      change Y z.snd - 0 = Y z.snd
      rw [sub_zero]
    have h2 : ‖sumOp S₀ Y - sumOp t 0‖ ≤ ρ₀ := by
      rw [h1]; exact norm_sumOp_le (by linarith) hY
    rw [inl_comp_comp_adjoint]
    exact (norm_sub_le_norm_sub_add_norm_sub Q (sumOp S₀ Y) (sumOp t 0)).trans (add_le_add hQS h2)
  · -- (5.13)
    have h1 := norm_le_norm_add_norm_sub' (aeval S₀ q) (aeval t q)
    have h2 : ‖sumOp (aeval S₀ q) (exp (s • Y))‖ ≤ M + 3 * η / 4 := norm_sumOp_le (by linarith) hYM
    have h3 := norm_le_norm_add_norm_sub' (exp (s • Q)) (sumOp (aeval S₀ q) (exp (s • Y)))
    linarith
  · refine (norm_comp_inl_sub_le (T := adjoint (aeval S₀ q)) (D := adjoint (exp (s • Y)))
      (a := η / 4) (b := b) ?_ ?_).trans (by linarith)
    · rw [← adjoint_sumOp, ← map_sub]; exact norm_adjoint_le hQe
    · rw [← map_sub]; exact norm_adjoint_le hqS₀

end Nilpotent

/-! ### Proposition 5.9 -/

/-- **Proposition 5.9** (`one:prop:convform`), which contains Theorem 5.6 (`thm:expconv`), from `LogNilSpec`. The new
block and its form are the level `B`. -/
theorem exists_expconv_form (hN : LogNilSpec) {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) (he : ‖e‖ = 1)
    (ht : ‖t‖ ≤ 1) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβK : IsBalanced βK t) (q : ℂ[X]) (hq : q.coeff 0 ≠ 0)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {η ε₃ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hε₃ : 0 < ε₃) (c₀ : ℕ) :
    ∃ (B : FLevel) (J : K →ₗᵢ[ℂ] B.K) (c : ℕ), c₀ ≤ c ∧ HoldsX t B.t J q σ c η ∧
      formNorm B.β ≤ formNorm βK + ε₃ ∧
      ∀ a a' : K, ‖B.β (J a) (J a') - βK a a'‖ ≤
        (ε₃ + η / 2 * (formNorm βK + ε₃)) * ‖a‖ * ‖a'‖ := by
  -- Step 0: the parameters
  set M := max 1 ‖aeval t q‖ with hM
  set Λ := ∑ k ∈ q.support, k * ‖q.coeff k‖ * (2 : ℝ) ^ (k - 1) with hΛ
  have hM1 : 1 ≤ M := le_max_left _ _
  have hqM : ‖aeval t q‖ ≤ M := le_max_right _ _
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun k _ => by positivity
  have hl0 : 0 ≤ l1 q := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hκ1 : 1 ≤ hb.kappa := one_le_kappa hb he ht
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hb.1
  set δ := min 1 (η / (8 * M)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδM : δ * M ≤ η / 8 := by
    calc δ * M ≤ η / (8 * M) * M := by gcongr; exact min_le_right _ _
      _ = η / 8 := by field_simp
  set εQ := η / (60 * hb.kappa * d * (M + 1)) with hεQ
  have hεQ0 : 0 < εQ := by
    have : 0 < hb.kappa := by linarith
    positivity
  obtain ⟨φ, hφ⟩ := exists_isStrictUpper hb
  obtain ⟨ρs, hρs0, hρs⟩ := exists_modelForm hb hφ hβK hε₃
  obtain ⟨b, c₁, hb0, -, hroots⟩ := exists_exp_roots q hq hb.1
  -- the bound for `ρ_0`
  set r := min (min 1 (εQ / 2)) (min (min (η / (4 * (Λ + 1))) (η / (12 * (l1 q + 1)))) ρs) with hr
  have hr0 : 0 < r := by
    refine lt_min (lt_min one_pos (by positivity)) (lt_min (lt_min ?_ ?_) hρs0) <;> positivity
  obtain ⟨c, hc⟩ := exists_nat_ge (max (max 1 (c₀ : ℝ)) (max c₁ (b / r)))
  have hc1R : (1 : ℝ) ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc1 : 1 ≤ c := by exact_mod_cast hc1R
  have hc₀ : c₀ ≤ c := by
    exact_mod_cast (le_max_right (1 : ℝ) (c₀ : ℝ)).trans ((le_max_left _ _).trans hc)
  have hcc₁ : c₁ ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcpos : (0 : ℝ) < c := by linarith
  set ρ₀ := b / c with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  have hρr : ρ₀ ≤ r := by
    have h1 : b / r ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
    rw [hρ₀, div_le_iff₀ hcpos]
    rwa [div_le_iff₀ hr0, mul_comm] at h1
  -- (5.7)
  have hρ1 : ρ₀ ≤ 1 := hρr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρQ : ρ₀ ≤ εQ / 2 := hρr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρΛ : Λ * ρ₀ ≤ η / 4 := by
    have h1 : ρ₀ ≤ η / (4 * (Λ + 1)) :=
      hρr.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hρq : 3 * (l1 q * ρ₀) ≤ η / 4 := by
    have h1 : ρ₀ ≤ η / (12 * (l1 q + 1)) :=
      hρr.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hρρ : ρ₀ ≤ ρs := hρr.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- (5.8)
  set γ := min (εQ / 2) (min (η / 4) (η / (4 * (c * Real.exp (c * (2 + 1)))))) with hγ
  have hγ0 : 0 < γ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hγQ : γ ≤ εQ / 2 := min_le_left _ _
  have hγη : γ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hγc : γ * (c * Real.exp (c * (2 + 1))) ≤ η / 4 := by
    have h1 : γ ≤ η / (4 * (c * Real.exp (c * (2 + 1)))) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 < c * Real.exp (c * (2 + 1)) := by positivity
    generalize c * Real.exp (c * (2 + 1)) = P at h1 h2 ⊢
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- Step 1: the model
  obtain ⟨Z, hZd, hZ⟩ := hroots c hcc₁ σ hσ
  set ζ : Fin d → ℂ := fun k => ((Z.equivFinOfCardEq hZd).symm k : ℂ) with hζdef
  have hζ : Function.Injective ζ :=
    Subtype.val_injective.comp (Z.equivFinOfCardEq hZd).symm.injective
  have hζρ (k : Fin d) : ‖ζ k‖ ≤ ρ₀ := (hZ _ ((Z.equivFinOfCardEq hZd).symm k).2).1
  have hζq (k : Fin d) : Complex.exp ((σ : ℂ) * ((c : ℝ) : ℂ) * ζ k) = q.eval (ζ k) :=
    (hZ _ ((Z.equivFinOfCardEq hZd).symm k).2).2
  set s : ℂ := ((σ * c : ℤ) : ℂ) with hs
  have hsσ : (σ : ℂ) * ((c : ℝ) : ℂ) = s := by rw [hs]; push_cast; rfl
  have hsn : ‖s‖ = c := by
    rw [← hsσ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
    rcases hσ with rfl | rfl <;> simp
  set S₀ := S0 t φ ζ with hS₀
  obtain ⟨w, hw1, hw⟩ := exists_eigenbasis_S0 ζ hφ hζ
  -- (5.9)
  have hS₀t : ‖S₀ - t‖ ≤ ρ₀ := norm_S0_sub_le _ _ _ hρ₀0.le hζρ
  have hS₀n : ‖S₀‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' S₀ t
    linarith
  have hS₀e : exp (s • S₀) = aeval S₀ q := exp_smul_S0 ζ hφ hζ fun k => by rw [← hsσ]; exact hζq k
  have hqS₀ : ‖aeval S₀ q - aeval t q‖ ≤ Λ * ρ₀ :=
    (norm_aeval_sub_aeval_le_sum hS₀n (ht.trans one_le_two) q).trans (by gcongr)
  -- (5.10)
  have hnode (k : Fin d) : max 1 ‖Complex.exp ((σ : ℂ) * ((c : ℝ) : ℂ) * ζ k)‖ ≤ M + l1 q * ρ₀ := by
    refine max_le (by linarith [mul_nonneg hl0 hρ₀0.le]) ?_
    rw [hζq]
    have h1 := norm_eval_sub_coeff_zero_le q (hζρ k) hρ1
    have h2 := norm_le_norm_add_norm_sub' (q.eval (ζ k)) (q.coeff 0)
    linarith [norm_coeff_zero_le hb q]
  obtain ⟨β', hβ', hβ'K⟩ := hρs ζ fun k => (hζρ k).trans hρρ
  have hβ'n : formNorm β' ≤ formNorm βK + ε₃ := by
    have h1 := formNorm_add_le βK (β' - βK)
    rw [add_sub_cancel] at h1
    linarith
  -- Step 2: the nilpotent operator
  obtain ⟨G, _, _, _, Y, Q, hQnil, hQS, hY, hYe, hform⟩ :=
    exists_exp_nilpotent_replacement hN hb.2.1 hb.1 hζ hw1 hw hζρ hσ hc1R hδ0 hδ1 hγ0
      (hγη.trans (by linarith))
  set j : K →ₗᵢ[ℂ] WithLp 2 (K × G) := inlₗᵢ K G with hj
  have hYM : ‖exp (s • Y)‖ ≤ M + 3 * η / 4 := by
    have : Nonempty (Fin d) := ⟨⟨0, hb.1⟩⟩
    rw [hsσ] at hYe
    simp only [hsσ] at hnode
    refine hYe.trans ?_
    have h1 : (⨆ k, max 1 ‖Complex.exp (s * ζ k)‖) ≤ M + l1 q * ρ₀ := ciSup_le hnode
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg δ)
    have h3 := exp_mul_add_le hδ0.le hδ1 hδM (mul_nonneg hl0 hρ₀0.le) hρq
    linarith
  obtain ⟨hQt, hQM, hfwd, hadj⟩ := nilpotent_estimates (q := q) (M := M) ht hqM hsn hρ1 hγη hη1
    hγc hρΛ hS₀t hS₀e hqS₀ hY hYM hQS
  have hQt' : ‖Q - j.toContinuousLinearMap ∘L t ∘L adjoint j.toContinuousLinearMap‖ ≤ εQ := by
    linarith
  -- Steps 3 and 4
  have hv : j e ≠ 0 := fun h => by
    have h1 := j.norm_map e
    rw [h, he, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨N, hQN⟩ := hQnil
  obtain ⟨n, -, hbE⟩ := exists_isBlock_cyclicSpan hv hQN
  obtain ⟨J, hX, hJ⟩ := exists_holdsX_of_near hb he ht hc1 hη0 hη1 j
    (E := cyclicSpan Q (j e)) map_mem_cyclicSpan pow_mem_cyclicSpan hQt' hQM hfwd hadj
  obtain ⟨βG, hβQ, hβQn⟩ := hform β' hβ'
  have hβHn := hβQn.trans hβ'n
  refine ⟨{ K := cyclicSpan Q (j e), d := n, t := Q.restrict map_mem_cyclicSpan,
            e := ⟨j e, self_mem_cyclicSpan⟩, isBlock := hbE,
            e_norm := (j.norm_map e).trans he, β := restrictForm (sumForm β' βG) _,
            bal := fun x y => hβQ (x : _) (y : _) },
    J, c, hc₀, hX, (formNorm_restrictForm_le _ _).trans hβHn, fun a a' => ?_⟩
  -- the form: `|β_H(Ja,Ja') − β̂(a,a')| ≤ (η/2)‖β̂‖‖a‖‖a'‖`
  have h1 := norm_form_sub_le (sumForm β' βG) ((cyclicSpan Q (j e)).subtypeₗᵢ.comp J) j hJ a a'
  have h2 : sumForm β' βG (j a) (j a') = β' a a' := by
    change β' a a' + βG 0 0 = _
    rw [map_zero, add_zero]
  rw [h2] at h1
  have h3 : ‖β' a a' - βK a a'‖ ≤ ε₃ * ‖a‖ * ‖a'‖ :=
    (norm_apply_le_formNorm (β' - βK) a a').trans (by gcongr)
  have h4 : 2 * (η / 4) * formNorm (sumForm β' βG) * ‖a‖ * ‖a'‖ ≤
      η / 2 * (formNorm βK + ε₃) * ‖a‖ * ‖a'‖ := by
    have h5 : 2 * (η / 4) = η / 2 := by ring
    rw [h5]; gcongr
  change ‖sumForm β' βG (J a : WithLp 2 (K × G)) (J a' : WithLp 2 (K × G)) - βK a a'‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (β' a a') _).trans
    ((add_le_add (h1.trans h4) h3).trans_eq ?_)
  ring

end TwoSided
