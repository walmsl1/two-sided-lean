/-
TwoSided/Basic/Estimates.lean — two elementary estimates, and the tests of a block.

Paper labels: `subsec:estimates` (Section 3.1), `eq:lip` (3.1), `eq:exp` (3.2), `eq:testlip` (3.3),
`subsec:blocks` (Section 2.1), `eq:tests` (2.1), `eq:Lt` (2.2), `lem:convlevel` (Lemma 5.7).

  Section 3.1. "Let X and Y be operators on a Banach space. … every polynomial p = Σ_k p_kz^k satisfies
     ‖p(X) − p(Y)‖ ≤ (Σ_{k≥1} k|p_k| max{‖X‖,‖Y‖}^{k−1}) ‖X − Y‖;                                   (3.1)
  if ‖X‖ ≤ 1 and ‖Y‖ ≤ 1, the factor is at most |p'|₁."
                                              (`norm_aeval_sub_aeval_le_sum`, `norm_aeval_sub_aeval_le_l1`)
  "‖e^X − e^Y‖ ≤ ‖X − Y‖ e^{‖X‖+‖X−Y‖}."                                       (3.2)   (`norm_exp_sub_exp_le`)
  "By (3.1) and the definition (2.2) of L(t), for every block (K,t,e) and all operators X and Y on a Hilbert
  space, ‖p(X) − p(Y)‖ ≤ L(t)‖X − Y‖ if p ∈ 𝒯(K,t), ‖X‖ ≤ 1, and ‖Y‖ ≤ 1."
                                                                      (3.3)   (`norm_aeval_sub_aeval_le_Lconst`)

  Section 2.1. "The set 𝒯(K,t) is convex and contains the zero polynomial. Since the operators t²,…,t^{d−1} are
  linearly independent, p ↦ ‖p(t)‖ is a norm on the finite-dimensional space of the polynomials in z²ℂ[z] of
  degree less than d, and 𝒯(K,t) is its closed unit ball. So this set is compact, and since |p'|₁
  depends continuously on p,
     L(t) = max{1, sup_{p ∈ 𝒯(K,t)} |p'|₁} < ∞."                                                        (2.2)
      (`convex_NTests`, `zero_mem_NTests`, `isCompact_coeff_NTests`, `bddAbove_l1_derivative_NTests`)

Route. That `L(t)` is finite is shown with the constant `κ` of the block instead of the equivalence of norms:
`|p|₁ ≤ κ‖e‖` for every test `p`, because the coefficients of `p` are the coordinates of `p(t)e`
(`l1_le_of_mem_NTests`). Mathlib has no topology on `ℂ[X]`; "compact" is stated for the set of the coefficient
vectors `(p_0, …, p_{d−1})`.
-/
import TwoSided.Common
import InvSubset.Gadget.Poly
import InvSubset.Blocks.Hankel

open Polynomial ContinuousLinearMap NormedSpace

noncomputable section

namespace TwoSided

open InvSubset

/-! ### (3.1) and (3.2) -/

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `‖X^k − Y^k‖ ≤ k r^{k−1} ‖X − Y‖` if `‖X‖, ‖Y‖ ≤ r`. -/
theorem norm_pow_sub_pow_le' {X Y : E →L[ℂ] E} {r : ℝ} (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) (k : ℕ) :
    ‖X ^ k - Y ^ k‖ ≤ k * r ^ (k - 1) * ‖X - Y‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hX
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : X ^ (k + 1) - Y ^ (k + 1) = X ^ k * (X - Y) + (X ^ k - Y ^ k) * Y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have hXk : ‖X ^ k‖ ≤ r ^ k := by
      cases k with
      | zero => rw [pow_zero, pow_zero]; exact norm_id_le
      | succ k => exact (norm_pow_le' X k.succ_pos).trans (by gcongr)
    have h2 : (k : ℝ) * r ^ (k - 1) * r = k * r ^ k := by
      cases k with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
    calc ‖X ^ (k + 1) - Y ^ (k + 1)‖
        ≤ ‖X ^ k‖ * ‖X - Y‖ + ‖X ^ k - Y ^ k‖ * ‖Y‖ := by
          rw [h1]; exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ r ^ k * ‖X - Y‖ + k * r ^ (k - 1) * ‖X - Y‖ * r := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * r ^ (k + 1 - 1) * ‖X - Y‖ := by
          rw [Nat.add_sub_cancel]; push_cast; linear_combination ‖X - Y‖ * h2

/-- **(3.1)**, with any `r ≥ max{‖X‖, ‖Y‖}`. The term `k = 0` of the sum is `0`. -/
theorem norm_aeval_sub_aeval_le_sum {X Y : E →L[ℂ] E} {r : ℝ} (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r)
    (p : ℂ[X]) :
    ‖aeval X p - aeval Y p‖ ≤ (∑ k ∈ p.support, k * ‖p.coeff k‖ * r ^ (k - 1)) * ‖X - Y‖ := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib, Finset.sum_mul]
  have h : ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k • X ^ k - p.coeff k • Y ^ k) =
      ∑ k ∈ p.support, (p.coeff k • X ^ k - p.coeff k • Y ^ k) := by
    refine (Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_).symm
    · exact Finset.mem_range_succ_iff.2 (le_natDegree_of_mem_supp k hk)
    · rw [notMem_support_iff.1 hk, zero_smul, zero_smul, sub_zero]
  rw [h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← smul_sub, norm_smul]
  calc ‖p.coeff k‖ * ‖X ^ k - Y ^ k‖ ≤ ‖p.coeff k‖ * (k * r ^ (k - 1) * ‖X - Y‖) := by
        gcongr; exact norm_pow_sub_pow_le' hX hY k
    _ = _ := by ring

/-- `|p'|₁ = Σ_k k|p_k|`. -/
theorem l1_derivative (p : ℂ[X]) : l1 (derivative p) = ∑ k ∈ p.support, k * ‖p.coeff k‖ := by
  have h1 : (derivative p).natDegree < p.natDegree + 1 :=
    (natDegree_derivative_le p).trans_lt (by omega)
  have h2 : ∑ k ∈ p.support, (k : ℝ) * ‖p.coeff k‖ =
      ∑ k ∈ Finset.range (p.natDegree + 1 + 1), (k : ℝ) * ‖p.coeff k‖ := by
    refine Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_
    · have := le_natDegree_of_mem_supp k hk
      exact Finset.mem_range.2 (by omega)
    · rw [notMem_support_iff.1 hk, norm_zero, mul_zero]
  rw [Gadget.l1_eq_sum_range_of_lt _ h1, h2,
    Finset.sum_range_succ' (fun k : ℕ => (k : ℝ) * ‖p.coeff k‖)]
  rw [Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_derivative, norm_mul, mul_comm]
  congr 1
  exact_mod_cast Complex.norm_natCast (k + 1)

/-- **(3.1) for `‖X‖, ‖Y‖ ≤ 1`**: `‖p(X) − p(Y)‖ ≤ |p'|₁ ‖X − Y‖`. -/
theorem norm_aeval_sub_aeval_le_l1 {X Y : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (p : ℂ[X]) :
    ‖aeval X p - aeval Y p‖ ≤ l1 (derivative p) * ‖X - Y‖ := by
  have h := norm_aeval_sub_aeval_le_sum hX hY p
  simpa only [one_pow, mul_one, ← l1_derivative] using h

/-- **(3.2)**: `‖e^X − e^Y‖ ≤ ‖X − Y‖ e^{‖X‖+‖X−Y‖}`. -/
theorem norm_exp_sub_exp_le [CompleteSpace E] (X Y : E →L[ℂ] E) :
    ‖exp X - exp Y‖ ≤ ‖X - Y‖ * Real.exp (‖X‖ + ‖X - Y‖) := by
  set r := ‖X‖ + ‖X - Y‖ with hr
  have hX : ‖X‖ ≤ r := le_add_of_nonneg_right (norm_nonneg _)
  have hY : ‖Y‖ ≤ r := by
    have := norm_sub_le X (X - Y)
    rwa [sub_sub_cancel] at this
  have hs := (exp_series_hasSum_exp' (𝕂 := ℂ) X).sub (exp_series_hasSum_exp' (𝕂 := ℂ) Y)
  have hg : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (k * r ^ (k - 1) * ‖X - Y‖))
      (‖X - Y‖ * Real.exp r) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    have he : HasSum (fun k : ℕ => r ^ k / (k.factorial : ℝ)) (Real.exp r) := by
      rw [Real.exp_eq_exp_ℝ]; exact expSeries_div_hasSum_exp r
    refine (he.mul_left ‖X - Y‖).congr_fun fun k => ?_
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  refine hs.norm_le_of_bounded hg fun k => ?_
  rw [← smul_sub, norm_smul, norm_inv, Complex.norm_natCast]
  gcongr
  exact norm_pow_sub_pow_le' hX hY k

end Banach

/-! ### The tests of a block -/

section Tests

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ}

theorem zero_mem_NTests (t : K →L[ℂ] K) (hd : 1 ≤ d) : (0 : ℂ[X]) ∈ NTests t d :=
  ⟨dvd_zero _, by rw [natDegree_zero]; exact hd, by simp⟩

/-- `ap + bq` is a test if `p` and `q` are and `|a| + |b| ≤ 1`. -/
theorem smul_add_smul_mem_NTests {p q : ℂ[X]} (hp : p ∈ NTests t d) (hq : q ∈ NTests t d) {a b : ℂ}
    (hab : ‖a‖ + ‖b‖ ≤ 1) : a • p + b • q ∈ NTests t d := by
  refine ⟨dvd_add (dvd_smul_of_dvd a hp.1) (dvd_smul_of_dvd b hq.1), ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (natDegree_smul_le a p).trans_lt hp.2.1
    · exact (natDegree_smul_le b q).trans_lt hq.2.1
  · rw [map_add, map_smul, map_smul]
    calc ‖a • aeval t p + b • aeval t q‖ ≤ ‖a‖ * ‖aeval t p‖ + ‖b‖ * ‖aeval t q‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
      _ ≤ ‖a‖ * 1 + ‖b‖ * 1 := by gcongr; exacts [hp.2.2, hq.2.2]
      _ ≤ 1 := by rwa [mul_one, mul_one]

/-- `𝒯(K,t)` is convex. -/
theorem convex_NTests (t : K →L[ℂ] K) (d : ℕ) : Convex ℝ (NTests t d) := by
  intro p hp q hq a b ha hb hab
  have h := smul_add_smul_mem_NTests hp hq (a := (a : ℂ)) (b := (b : ℂ))
    (by rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hab])
  have hs (c : ℝ) (r : ℂ[X]) : (c : ℂ) • r = c • r := by
    ext k; simp [coeff_smul]
  rwa [hs, hs] at h

/-- The mean value of two tests is a test (used in Lemma 5.7). -/
theorem half_smul_add_mem_NTests {p q : ℂ[X]} (hp : p ∈ NTests t d) (hq : q ∈ NTests t d) :
    (1 / 2 : ℂ) • (p + q) ∈ NTests t d := by
  rw [smul_add]
  exact smul_add_smul_mem_NTests hp hq (by norm_num)

/-- `p(t)e = Σ_{i<d} p_i t^ie`, so the coordinates of `p(t)e` in the chain are the coefficients of `p`. -/
theorem _root_.InvSubset.IsBlock.repr_aeval (hb : IsBlock t e d) {p : ℂ[X]} (hp : p.natDegree < d)
    (i : Fin d) : hb.powBasis.repr (aeval t p e) i = p.coeff i := by
  have h : aeval t p e = ∑ i : Fin d, p.coeff i • hb.powBasis i := by
    rw [aeval_eq_sum_range' hp, Finset.sum_range, sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hb.powBasis_apply]; rfl
  rw [h, hb.powBasis.repr_sum_self]

variable [FiniteDimensional ℂ K]

/-- `|p|₁ ≤ κ ‖p(t)‖ ‖e‖` for every polynomial `p` of degree less than `d`. -/
theorem l1_le_kappa_mul (hb : IsBlock t e d) {p : ℂ[X]} (hp : p.natDegree < d) :
    l1 p ≤ hb.kappa * (‖aeval t p‖ * ‖e‖) := by
  rw [Gadget.l1_eq_sum_range_of_lt p hp, Finset.sum_range]
  calc ∑ i : Fin d, ‖p.coeff i‖ = ∑ i, ‖hb.powBasis.repr (aeval t p e) i‖ :=
        Finset.sum_congr rfl fun i _ => by rw [hb.repr_aeval hp]
    _ ≤ hb.kappa * ‖aeval t p e‖ := hb.sum_norm_repr_le_kappa _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_opNorm _ _) hb.kappa_nonneg

/-- The tests of a block are bounded in the coefficient norm: `|p|₁ ≤ κ‖e‖`. -/
theorem l1_le_of_mem_NTests (hb : IsBlock t e d) {p : ℂ[X]} (hp : p ∈ NTests t d) :
    l1 p ≤ hb.kappa * ‖e‖ := by
  refine (l1_le_kappa_mul hb hp.2.1).trans (mul_le_mul_of_nonneg_left ?_ hb.kappa_nonneg)
  exact mul_le_of_le_one_left (norm_nonneg _) hp.2.2

/-- **`L(t) < ∞`**: the supremum in (2.2) is over a set which is bounded above. -/
theorem bddAbove_l1_derivative_NTests (hb : IsBlock t e d) :
    BddAbove ((fun p : ℂ[X] => l1 (derivative p)) '' NTests t d) := by
  refine ⟨d * (hb.kappa * ‖e‖), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (l1_le_of_mem_NTests hb hp) d.cast_nonneg)
  change l1 (derivative p) ≤ _
  rw [l1_derivative, l1, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have : k ≤ d := (le_natDegree_of_mem_supp k hk).trans hp.2.1.le
  gcongr

omit [FiniteDimensional ℂ K] in
theorem one_le_Lconst (t : K →L[ℂ] K) (d : ℕ) : 1 ≤ Lconst t d := le_max_left _ _

omit [FiniteDimensional ℂ K] in
theorem Lconst_pos (t : K →L[ℂ] K) (d : ℕ) : 0 < Lconst t d := zero_lt_one.trans_le (one_le_Lconst t d)

/-- `|p'|₁ ≤ L(t)` for every test `p`. -/
theorem l1_derivative_le_Lconst (hb : IsBlock t e d) {p : ℂ[X]} (hp : p ∈ NTests t d) :
    l1 (derivative p) ≤ Lconst t d :=
  (le_csSup (bddAbove_l1_derivative_NTests hb) ⟨p, hp, rfl⟩).trans (le_max_right _ _)

/-- **(3.3)**: `‖p(X) − p(Y)‖ ≤ L(t)‖X − Y‖` for a test `p` of the block `(K,t,e)` and operators with
`‖X‖, ‖Y‖ ≤ 1` on any normed space. -/
theorem norm_aeval_sub_aeval_le_Lconst (hb : IsBlock t e d) {p : ℂ[X]} (hp : p ∈ NTests t d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : E →L[ℂ] E} (hX : ‖X‖ ≤ 1)
    (hY : ‖Y‖ ≤ 1) : ‖aeval X p - aeval Y p‖ ≤ Lconst t d * ‖X - Y‖ :=
  (norm_aeval_sub_aeval_le_l1 hX hY p).trans
    (mul_le_mul_of_nonneg_right (l1_derivative_le_Lconst hb hp) (norm_nonneg _))

/-- **`𝒯(K,t)` is compact**, as the set of the coefficient vectors `(p_0, …, p_{d−1})` of the tests. -/
theorem isCompact_coeff_NTests (hb : IsBlock t e d) :
    IsCompact ((fun (p : ℂ[X]) (i : Fin d) => p.coeff i) '' NTests t d) := by
  have hset : (fun (p : ℂ[X]) (i : Fin d) => p.coeff i) '' NTests t d =
      {a : Fin d → ℂ | (∀ i : Fin d, (i : ℕ) < 2 → a i = 0) ∧
        ‖∑ i : Fin d, a i • t ^ (i : ℕ)‖ ≤ 1} := by
    ext a
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨fun i hi => X_pow_dvd_iff.1 hp.1 i hi, ?_⟩
      have h := hp.2.2
      rwa [aeval_eq_sum_range' hp.2.1, Finset.sum_range] at h
    · rintro ⟨h0, h1⟩
      have hc (j : ℕ) : (∑ i : Fin d, C (a i) * X ^ (i : ℕ)).coeff j =
          if h : j < d then a ⟨j, h⟩ else 0 := by
        simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
        split_ifs with h
        · rw [Finset.sum_eq_single ⟨j, h⟩]
          · simp
          · intro i _ hi
            exact ite_eq_right fun hj => hi (Fin.ext hj.symm)
          · simp
        · exact Finset.sum_eq_zero fun i _ => ite_eq_right fun hj => h (by rw [hj]; exact i.2)
      have hdeg : (∑ i : Fin d, C (a i) * X ^ (i : ℕ)).natDegree < d := by
        have hd := hb.1
        refine Nat.lt_of_le_pred hd (natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_)
        rw [hc, dite_eq_right (by rw [Nat.pred_eq_sub_one] at hm; omega)]
      refine ⟨∑ i : Fin d, C (a i) * X ^ (i : ℕ), ⟨?_, hdeg, ?_⟩, ?_⟩
      · refine X_pow_dvd_iff.2 fun j hj => ?_
        rw [hc]
        split_ifs with h
        · exact h0 ⟨j, h⟩ hj
        · rfl
      · rw [aeval_eq_sum_range' hdeg, Finset.sum_range]
        simpa [hc] using h1
      · funext i
        simp [hc]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [hset]
    refine IsClosed.inter ?_ ?_
    · have h : {a : Fin d → ℂ | ∀ i : Fin d, (i : ℕ) < 2 → a i = 0} =
          ⋂ i : Fin d, ⋂ _ : (i : ℕ) < 2, {a | a i = 0} := by ext a; simp
      change IsClosed {a : Fin d → ℂ | ∀ i : Fin d, (i : ℕ) < 2 → a i = 0}
      rw [h]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    · exact isClosed_le (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).smul continuous_const).norm continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℂ)) (r := hb.kappa * ‖e‖)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (mul_nonneg hb.kappa_nonneg (norm_nonneg _))]
    intro i
    refine le_trans ?_ (l1_le_of_mem_NTests hb hp)
    rw [Gadget.l1_eq_sum_range_of_lt p hp.2.1]
    exact Finset.single_le_sum (f := fun k => ‖p.coeff k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 i.2)

end Tests

end TwoSided
