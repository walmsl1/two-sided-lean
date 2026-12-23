import TwoSided.Conv.VonNeumann
import TwoSided.Conv.LogNilSpec

/-!
# The nilpotent operators `N_ζ` (Lemma 5.4)

Paper labels: `lem:lognil` (Lemma 5.4), `eq:box` (5.3), `eq:vN` (5.2), `eq:flip` (5.1),
`prop:expnil` (Proposition 5.5), `subsec:expconv` (Section 5.1).

Paper (`two_sided.tex`), Section 5.1:

> **Lemma 5.4.** Let `a ≥ 1`, `r = 1 - e^{-a}`, and
> `ℓ_r(z) = log (1/(1-rz)) = Σ_{k≥1} (r^k/k) z^k`  (`|z| < 1/r`).
> For an integer `N ≥ 1` and `ζ ∈ ℂ` let
> `N_ζ = (ζ/a) ℓ_r(U_N) = (ζ/a) Σ_{k=1}^{N-1} (r^k/k) U_N^k`,
> an operator on `ℂ^N`; here `U_N`, the flip `𝒞`, and the basis `u_0, …, u_{N-1}` of `ℂ^N` are those
> introduced above. Then:
> (a) `N_ζ^N = 0`, `𝒞 N_ζ 𝒞 = N_ζ^*`, and `‖N_ζ‖ ≤ |ζ|`.
> (b) For every real number `s`, `‖e^{sN_ζ}‖ ≤ exp(max{0, Re(sζ)} + 2|sζ|/a)`.
> (c) The unit vector `y = N^{-1/2} Σ_{j<N} u_j` satisfies `𝒞y = y` and
>     `‖N_ζ y - ζy‖ = ‖N_ζ^* y - \bar ζ y‖ ≤ (|ζ|/a) e^a N^{-1/2}`.

and from its proof, for `|z| ≤ 1`:

> (5.3)  `-log 2 ≤ -log(1+r) ≤ Re ℓ_r(z) ≤ -log(1-r) = a`,  `|Im ℓ_r(z)| ≤ arcsin r < π/2`,
> and `ℓ_r(1) = a`.

**Lean.** `U_N`, `𝒞` are `InvSubset.truncShift N`, `InvSubset.flipC`; the form `⟨x, 𝒞x'⟩` is
`InvSubset.flipForm N`. `ellFun r` is `ℓ_r`, `ellOp r N` is `ℓ_r(U_N)`, `NZ a ζ N` is `N_ζ`, `flatY N` is
`y` (`flatY_apply`).
* (5.3): `ellFun_box`, `ellFun_one`.
* (a): `NZ_pow_self`; `flipC_NZ_flipC` and, on the form, `isBalanced_flipForm_NZ`; `norm_NZ_le`.
* (b): `norm_exp_NZ_le` (`s = 1`), `norm_exp_smul_NZ_le` (every `s`).
* (c): `exists_flat`; the equality of the two norms is `norm_adjoint_NZ_flatY`.
* All of it as `LogNilSpec` of `TwoSided/Conv/LogNilSpec.lean`: `logNilSpec`.

**Where Lean differs from the paper** (`DEVIATIONS.md`, V1 to V5). (5.2) is used for polynomials only: for
the Taylor polynomials `ellPoly r M` of `ℓ_r`, which converge uniformly on the closed disc
(`exists_ellPoly_near`), and for the partial sums of the exponential series
(`norm_exp_aeval_truncShift_le`). Parts (a) and (c) do not use (5.2), as in the paper. In (a),
`‖ℓ_r(U_N)‖ ≤ Σ_{k≥1} r^k/k = a` by the triangle inequality, because `‖U_N‖ ≤ 1` (`norm_ellOp_le`). In (c),
`‖U_N^k y - y‖ ≤ k N^{-1/2}` because `‖U_N‖ ≤ 1`, and `Σ_k (r^k/k) k ≤ 1/(1-r) = e^a`.
-/

open Polynomial ContinuousLinearMap InvSubset Filter Topology
open scoped InnerProductSpace ComplexConjugate Nat

noncomputable section

namespace TwoSided

variable {N : ℕ}

/-! ### Exponentials of polynomials in `U_N` -/

/-- If `Re p ≤ B` on the unit circle, then `‖exp(p(U_N))‖ ≤ e^B`. -/
theorem norm_exp_aeval_truncShift_le (p : ℂ[X]) {B : ℝ}
    (hB : ∀ z : ℂ, ‖z‖ = 1 → (p.eval z).re ≤ B) :
    ‖NormedSpace.exp (aeval (truncShift N) p)‖ ≤ Real.exp B := by
  have : CompleteSpace (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
    FiniteDimensional.complete ℂ _
  obtain ⟨R, hR⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun z => p.eval z) p.continuous.continuousOn
  let q : ℕ → ℂ[X] := fun n => ∑ k ∈ Finset.range n, C ((k ! : ℂ)⁻¹) * p ^ k
  have hq : Tendsto (fun n => ‖aeval (truncShift N) (q n)‖) atTop
      (𝓝 ‖NormedSpace.exp (aeval (truncShift N) p)‖) := by
    refine Tendsto.norm ?_
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
      (aeval (truncShift N) p)).tendsto_sum_nat
    refine h.congr fun n => ?_
    simp only [q, map_sum, map_mul, aeval_C, map_pow, Algebra.algebraMap_eq_smul_one, smul_one_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine le_of_tendsto hq ?_
  have hu := tendstoUniformlyOn_tsum_nat (f := fun k (z : ℂ) => (p.eval z) ^ k / (k ! : ℂ))
    (s := Metric.sphere (0 : ℂ) 1) (Real.summable_pow_div_factorial R) (fun k z hz => by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      gcongr
      exact hR z hz)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with n hn
  refine norm_aeval_truncShift_le _ fun z hz => ?_
  have h1 := hn z (by simpa using hz)
  have h2 : ∑' k : ℕ, (p.eval z) ^ k / (k ! : ℂ) = Complex.exp (p.eval z) := by
    rw [Complex.exp_eq_exp_ℂ]; exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
  have h3 : (q n).eval z = ∑ k ∈ Finset.range n, (p.eval z) ^ k / (k ! : ℂ) := by
    simp only [q, eval_finsetSum, eval_mul, eval_C, eval_pow]
    exact Finset.sum_congr rfl fun k _ => by rw [div_eq_inv_mul]
  rw [h2, dist_eq_norm, ← h3] at h1
  have h4 : ‖Complex.exp (p.eval z)‖ ≤ Real.exp B := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (hB z hz)
  have h5 := norm_sub_norm_le ((q n).eval z) (Complex.exp (p.eval z))
  rw [norm_sub_rev] at h5
  linarith

/-! ### The function `ℓ_r` and its Taylor polynomials -/

/-- The paper's `ℓ_r(z) = log (1/(1-rz)) = -Log(1 - rz)`. -/
def ellFun (r : ℝ) (z : ℂ) : ℂ := -Complex.log (1 - r * z)

/-- The Taylor polynomial `Σ_{1 ≤ k < M} (r^k/k) z^k` of `ℓ_r`. -/
def ellPoly (r : ℝ) (M : ℕ) : ℂ[X] := ∑ k ∈ Finset.Ico 1 M, C ((r ^ k / k : ℝ) : ℂ) * X ^ k

/-- `ℓ_r(U_N) = Σ_{1 ≤ k < N} (r^k/k) U_N^k`. -/
def ellOp (r : ℝ) (N : ℕ) : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  ∑ k ∈ Finset.Ico 1 N, ((r ^ k / k : ℝ) : ℂ) • truncShift N ^ k

/-- The paper's `N_ζ = (ζ/a) ℓ_r(U_N)`, `r = 1 - e^{-a}`. -/
def NZ (a : ℝ) (ζ : ℂ) (N : ℕ) : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  (ζ / a) • ellOp (1 - Real.exp (-a)) N

theorem aeval_ellPoly (r : ℝ) {M : ℕ} (hM : N ≤ M) :
    aeval (truncShift N) (ellPoly r M) = ellOp r N := by
  have h1 : aeval (truncShift N) (ellPoly r M) =
      ∑ k ∈ Finset.Ico 1 M, ((r ^ k / k : ℝ) : ℂ) • truncShift N ^ k := by
    simp only [ellPoly, map_sum, map_mul, aeval_C, map_pow, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_one_mul]
  rw [h1, ellOp]
  refine (Finset.sum_subset (Finset.Ico_subset_Ico_right hM) fun k hk hk' => ?_).symm
  simp only [Finset.mem_Ico, not_and, not_lt] at hk hk'
  have h0 : truncShift N ^ k = 0 := pow_eq_zero_of_le (hk' hk.1) (truncShift_pow_self N)
  ext x i
  rw [smul_apply, h0]
  simp

theorem eval_ellPoly (r : ℝ) (M : ℕ) (z : ℂ) :
    (ellPoly r M).eval z = ∑ k ∈ Finset.range M, ((r : ℂ) * z) ^ k / k := by
  rw [ellPoly, eval_finsetSum]
  refine Finset.sum_subset_zero_on_sdiff (fun k hk => ?_) (fun k hk => ?_) (fun k _ => ?_)
  · simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; exact hk.2
  · have : k = 0 := by
      simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_range] at hk; omega
    simp [this]
  · simp only [eval_mul, eval_C, eval_pow, eval_X]; push_cast; ring

/-- The Taylor polynomials converge to `ℓ_r`, uniformly on the closed unit disc. -/
theorem exists_ellPoly_near {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, N ≤ M ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(ellPoly r M).eval z - ellFun r z‖ < ε := by
  have hu := tendstoUniformlyOn_tsum_nat (f := fun k (z : ℂ) => ((r : ℂ) * z) ^ k / k)
    (s := {z : ℂ | ‖z‖ ≤ 1}) (summable_geometric_of_lt_one hr0 hr1) (fun k z hz => by
      have h1 : ‖(r : ℂ) * z‖ ≤ r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        exact mul_le_of_le_one_right hr0 hz
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [norm_div, norm_pow, Complex.norm_natCast]
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        exact (div_le_self (by positivity) hk').trans (pow_le_pow_left₀ (norm_nonneg _) h1 k))
  obtain ⟨M, hM, hNM⟩ := ((Metric.tendstoUniformlyOn_iff.1 hu ε hε).and
    (eventually_ge_atTop N)).exists
  refine ⟨M, hNM, fun z hz => ?_⟩
  have h := hM z hz
  have hrz : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact (mul_le_of_le_one_right hr0 hz).trans_lt hr1
  rw [(Complex.hasSum_taylorSeries_neg_log hrz).tsum_eq, ← eval_ellPoly, dist_comm,
    dist_eq_norm] at h
  exact h

/-! ### (5.3), `eq:box` -/

section Box

variable {a : ℝ}

theorem rad_nonneg (ha : 0 ≤ a) : 0 ≤ 1 - Real.exp (-a) := by
  have := Real.exp_le_one_iff.2 (neg_nonpos.2 ha); linarith

theorem rad_lt_one (a : ℝ) : 1 - Real.exp (-a) < 1 := by
  have := Real.exp_pos (-a); linarith

/-- `ℓ_r(1) = a`. -/
theorem ellFun_one (a : ℝ) : ellFun (1 - Real.exp (-a)) 1 = a := by
  rw [ellFun]
  have : (1 : ℂ) - ((1 - Real.exp (-a) : ℝ) : ℂ) * 1 = ((Real.exp (-a) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  simp

/-- **(5.3), `eq:box`.** For `|z| ≤ 1`: `-log 2 ≤ Re ℓ_r(z) ≤ a` and `|Im ℓ_r(z)| ≤ π/2`. -/
theorem ellFun_box (ha : 0 ≤ a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    -Real.log 2 ≤ (ellFun (1 - Real.exp (-a)) z).re ∧ (ellFun (1 - Real.exp (-a)) z).re ≤ a ∧
      |(ellFun (1 - Real.exp (-a)) z).im| ≤ Real.pi / 2 := by
  set r := 1 - Real.exp (-a) with hr
  have hr0 : 0 ≤ r := rad_nonneg ha
  have hr1 : r < 1 := rad_lt_one a
  set w : ℂ := 1 - r * z with hw
  have h1 : ‖(r : ℂ) * z‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact mul_le_of_le_one_right hr0 hz
  have h2 : 1 - r ≤ w.re := by
    have := (Complex.abs_re_le_norm ((r : ℂ) * z)).trans h1
    rw [hw, Complex.sub_re, Complex.one_re]
    linarith [le_abs_self ((r : ℂ) * z).re]
  have h3 : 1 - r ≤ ‖w‖ := h2.trans (Complex.re_le_norm w)
  have h4 : ‖w‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) ((r : ℂ) * z)
    rw [norm_one] at this
    linarith
  have h5 : 0 < 1 - r := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [ellFun, Complex.neg_re, Complex.log_re]
    exact neg_le_neg (Real.log_le_log (h5.trans_le h3) h4)
  · rw [ellFun, Complex.neg_re, Complex.log_re]
    have h6 := Real.log_le_log h5 h3
    have h7 : Real.log (1 - r) = -a := by rw [hr, sub_sub_cancel, Real.log_exp]
    linarith
  · rw [ellFun, Complex.neg_im, abs_neg, Complex.log_im]
    exact Complex.abs_arg_le_pi_div_two_iff.2 (h5.le.trans h2)

/-- `Re(ζ ℓ_r(z)) ≤ max{0, Re ζ} a + 2|ζ|` for `|z| ≤ 1`. -/
theorem re_mul_ellFun_le (ha : 0 ≤ a) (ζ : ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (ζ * ellFun (1 - Real.exp (-a)) z).re ≤ max 0 ζ.re * a + 2 * ‖ζ‖ := by
  obtain ⟨h1, h2, h3⟩ := ellFun_box ha hz
  set u := (ellFun (1 - Real.exp (-a)) z).re
  set v := (ellFun (1 - Real.exp (-a)) z).im
  have h4 := Real.log_two_lt_d9
  have h5 := Real.pi_lt_d2
  have h6 : ζ.re * u ≤ max 0 ζ.re * a + |ζ.re| * 0.7 := by
    rcases le_total 0 ζ.re with h | h
    · rw [max_eq_right h, abs_of_nonneg h]; nlinarith
    · rw [max_eq_left h, abs_of_nonpos h]; nlinarith
  have h7 : -(ζ.im * v) ≤ |ζ.im| * 1.575 := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    gcongr
    linarith
  have h8 : |ζ.re| * 0.7 + |ζ.im| * 1.575 ≤ 2 * ‖ζ‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h9 : ‖ζ‖ ^ 2 = |ζ.re| ^ 2 + |ζ.im| ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
    nlinarith [sq_nonneg (|ζ.re| * 1.575 - |ζ.im| * 0.7), sq_nonneg |ζ.re|, sq_nonneg |ζ.im|]
  rw [Complex.mul_re]
  linarith

end Box

/-! ### Lemma 5.4 -/

section Lemma

variable {a : ℝ} {ζ : ℂ}

/-- `s N_ζ = N_{sζ}`. -/
theorem smul_NZ (s : ℂ) (a : ℝ) (ζ : ℂ) (N : ℕ) : s • NZ a ζ N = NZ a (s * ζ) N := by
  rw [NZ, NZ, smul_smul, mul_div_assoc]

theorem NZ_eq_aeval (a : ℝ) (ζ : ℂ) {M : ℕ} (hM : N ≤ M) :
    NZ a ζ N = aeval (truncShift N) (C (ζ / a) * ellPoly (1 - Real.exp (-a)) M) := by
  rw [NZ, map_mul, aeval_C, aeval_ellPoly _ hM, Algebra.algebraMap_eq_smul_one, smul_one_mul]

/-- **Lemma 5.4(a), first statement.** -/
theorem NZ_pow_self : NZ a ζ N ^ N = 0 := by
  have h1 : (X : ℂ[X]) ∣ C (ζ / a) * ellPoly (1 - Real.exp (-a)) N := by
    refine Dvd.dvd.mul_left (Finset.dvd_sum fun k hk => ?_) _
    exact Dvd.dvd.mul_left (dvd_pow_self X (by simp only [Finset.mem_Ico] at hk; omega)) _
  obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd h1 N
  rw [NZ_eq_aeval a ζ le_rfl, ← map_pow, hq, map_mul, map_pow, aeval_X, truncShift_pow_self,
    zero_mul]

/-- **Lemma 5.4(a), second statement**, `𝒞 N_ζ 𝒞 = N_ζ^*`, as a statement on the flip form. -/
theorem isBalanced_flipForm_NZ : IsBalanced (flipForm N) (NZ a ζ N) := by
  rw [NZ_eq_aeval a ζ le_rfl]; exact isBalanced_flipForm_truncShift.aeval _

/-- **Lemma 5.4(a), second statement**: `𝒞 N_ζ 𝒞 = N_ζ^*`. -/
theorem flipC_NZ_flipC (x : EuclideanSpace ℂ (Fin N)) :
    flipC (NZ a ζ N (flipC x)) = adjoint (NZ a ζ N) x := by
  rw [NZ_eq_aeval a ζ le_rfl]; exact flipC_aeval_truncShift_flipC _ x

/-- `‖ℓ_r(U_N)‖ ≤ a`, by the triangle inequality: `‖U_N‖ ≤ 1` and `Σ_{k≥1} r^k/k = ℓ_r(1) = a`. -/
theorem norm_ellOp_le (ha : 0 ≤ a) : ‖ellOp (1 - Real.exp (-a)) N‖ ≤ a := by
  have hr0 := rad_nonneg ha
  have hr1 := rad_lt_one a
  set r := 1 - Real.exp (-a) with hr
  have hlog : Real.log (1 - r) = -a := by rw [hr, sub_sub_cancel, Real.log_exp]
  have hsum : HasSum (fun n : ℕ => r ^ (n + 1) / ((n : ℝ) + 1)) a := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := r) (by rwa [abs_of_nonneg hr0])
    rwa [hlog, neg_neg] at h
  calc ‖ellOp r N‖ ≤ ∑ k ∈ Finset.Ico 1 N, r ^ k / k := by
        rw [ellOp]
        refine norm_sum_le_of_le _ fun k hk => ?_
        have hk1 : 0 < k := (Finset.mem_Ico.1 hk).1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity)
          ((norm_pow_le' _ hk1).trans (pow_le_one₀ (norm_nonneg _) norm_truncShift_le_one))
    _ = ∑ n ∈ Finset.range (N - 1), r ^ (n + 1) / ((n : ℝ) + 1) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [add_comm 1 n, Nat.cast_add, Nat.cast_one]
    _ ≤ a := sum_le_hasSum _ (fun n _ => by positivity) hsum

/-- **Lemma 5.4(a), third statement**: `‖N_ζ‖ ≤ |ζ|`. -/
theorem norm_NZ_le (ha : 1 ≤ a) : ‖NZ a ζ N‖ ≤ ‖ζ‖ := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  rw [NZ, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  calc _ ≤ ‖ζ‖ / a * a := by gcongr; exact norm_ellOp_le ha0.le
    _ = ‖ζ‖ := by field_simp

/-- **Lemma 5.4(b)** for `s = 1`. -/
theorem norm_exp_NZ_le (ha : 1 ≤ a) :
    ‖NormedSpace.exp (NZ a ζ N)‖ ≤ Real.exp (max 0 ζ.re + 2 * ‖ζ‖ / a) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have key : ∀ δ : ℝ, 0 < δ →
      ‖NormedSpace.exp (NZ a ζ N)‖ ≤ Real.exp (max 0 ζ.re + 2 * ‖ζ‖ / a + δ) := by
    intro δ hδ
    have hε : 0 < δ / (‖ζ / a‖ + 1) := by positivity
    obtain ⟨M, hNM, hM⟩ := exists_ellPoly_near (rad_nonneg ha0.le) (rad_lt_one a) N hε
    rw [NZ_eq_aeval a ζ hNM]
    refine norm_exp_aeval_truncShift_le _ fun z hz => ?_
    set P := (ellPoly (1 - Real.exp (-a)) M).eval z
    set L := ellFun (1 - Real.exp (-a)) z with hL
    have h1 : (ζ / a * (P - L)).re ≤ δ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      have h2 : ‖P - L‖ ≤ δ / (‖ζ / a‖ + 1) := (hM z hz.le).le
      calc _ ≤ (‖ζ / a‖ + 1) * (δ / (‖ζ / a‖ + 1)) := by gcongr; linarith
        _ = δ := by field_simp
    have h3 : (ζ / a * L).re ≤ max 0 ζ.re + 2 * ‖ζ‖ / a := by
      have h4 : ζ / a * L = (ζ * L) / (a : ℂ) := by ring
      rw [h4, Complex.div_ofReal_re, div_le_iff₀ ha0]
      refine (re_mul_ellFun_le ha0.le ζ hz.le).trans_eq ?_
      field_simp
    rw [eval_mul, eval_C]
    have h5 : ζ / a * P = ζ / a * L + ζ / a * (P - L) := by ring
    rw [h5, Complex.add_re]
    linarith
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ))
    (f := fun δ => Real.exp (max 0 ζ.re + 2 * ‖ζ‖ / a + δ)) ?_
    (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)
  have hc : Continuous fun δ : ℝ => Real.exp (max 0 ζ.re + 2 * ‖ζ‖ / a + δ) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Lemma 5.4(b)**, for every `s`; the paper has real `s`, and the proof does not use it. -/
theorem norm_exp_smul_NZ_le (ha : 1 ≤ a) (s : ℂ) :
    ‖NormedSpace.exp (s • NZ a ζ N)‖ ≤ Real.exp (max 0 (s * ζ).re + 2 * ‖s * ζ‖ / a) := by
  rw [smul_NZ]; exact norm_exp_NZ_le ha

/-! #### Part (c) -/

/-- The paper's unit vector `y = N^{-1/2} Σ_{j<N} u_j`. -/
def flatY (N : ℕ) : EuclideanSpace ℂ (Fin N) := flatVec N 1

theorem flatY_apply (k : Fin N) : flatY N k = ((√N)⁻¹ : ℂ) := by
  rw [flatY, flatVec_apply, one_zpow, mul_one]

theorem norm_truncShift_pow_flatY_le (hN : 1 ≤ N) (k : ℕ) :
    ‖(truncShift N ^ k) (flatY N) - flatY N‖ ≤ k * (√N)⁻¹ := by
  have h1 : ‖truncShift N (flatY N) - flatY N‖ = (√N)⁻¹ := by
    simpa [flatY] using norm_truncShift_flatVec (N := N) (s := 1) norm_one hN
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : (truncShift N ^ (k + 1)) (flatY N) - flatY N =
        truncShift N ((truncShift N ^ k) (flatY N) - flatY N) +
          (truncShift N (flatY N) - flatY N) := by
      rw [pow_succ', mul_apply_eq_comp, map_sub]; abel
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    have h3 := le_of_opNorm_le _ (norm_truncShift_le_one (N := N))
      ((truncShift N ^ k) (flatY N) - flatY N)
    rw [Nat.cast_succ]
    linarith

/-- `‖ℓ_r(U_N) y - a y‖ ≤ e^a N^{-1/2}`. -/
theorem norm_ellOp_flatY_le (ha : 0 ≤ a) (hN : 1 ≤ N) :
    ‖ellOp (1 - Real.exp (-a)) N (flatY N) - (a : ℂ) • flatY N‖ ≤ Real.exp a * (√N)⁻¹ := by
  have hr0 := rad_nonneg ha
  have hr1 := rad_lt_one a
  have hy : ‖flatY N‖ = 1 := norm_flatVec norm_one hN
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨M, hNM, hM⟩ := exists_ellPoly_near hr0 hr1 N hε
  have h1 := hM 1 norm_one.le
  rw [ellFun_one] at h1
  set r := 1 - Real.exp (-a) with hr
  set P := ellPoly r M with hP
  have h2 : aeval (truncShift N) P (flatY N) - P.eval 1 • flatY N =
      ∑ k ∈ Finset.Ico 1 M, ((r ^ k / k : ℝ) : ℂ) •
        ((truncShift N ^ k) (flatY N) - flatY N) := by
    simp only [hP, ellPoly, map_sum, map_mul, aeval_C, map_pow, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_one_mul, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_X, one_pow, mul_one, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib, sum_apply,
      smul_apply]
  have h3 : ‖aeval (truncShift N) P (flatY N) - P.eval 1 • flatY N‖ ≤
      Real.exp a * (√N)⁻¹ := by
    rw [h2]
    calc _ ≤ ∑ k ∈ Finset.Ico 1 M, r ^ k * (√N)⁻¹ := by
          refine norm_sum_le_of_le _ fun k hk => ?_
          have hk1 : (0 : ℝ) < k := by
            simp only [Finset.mem_Ico] at hk; exact_mod_cast hk.1
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          calc _ ≤ r ^ k / k * (k * (√N)⁻¹) := by
                gcongr; exact norm_truncShift_pow_flatY_le hN k
            _ = r ^ k * (√N)⁻¹ := by field_simp
      _ = (∑ k ∈ Finset.Ico 1 M, r ^ k) * (√N)⁻¹ := by rw [Finset.sum_mul]
      _ ≤ Real.exp a * (√N)⁻¹ := by
          gcongr
          calc _ ≤ ∑' k : ℕ, r ^ k := (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _
                fun k _ => pow_nonneg hr0 k
            _ = Real.exp a := by
                rw [tsum_geometric_of_lt_one hr0 hr1, hr, sub_sub_cancel, Real.exp_neg, inv_inv]
  rw [← aeval_ellPoly r hNM, ← hP]
  have h4 : aeval (truncShift N) P (flatY N) - (a : ℂ) • flatY N =
      (aeval (truncShift N) P (flatY N) - P.eval 1 • flatY N) +
        (P.eval 1 - (a : ℂ)) • flatY N := by
    rw [sub_smul]; abel
  rw [h4]
  refine (norm_add_le _ _).trans (add_le_add h3 ?_)
  rw [norm_smul, hy, mul_one]
  exact h1.le

/-- **Lemma 5.4(c)**, the equality: `‖N_ζ^* y - \bar ζ y‖ = ‖N_ζ y - ζ y‖`. -/
theorem norm_adjoint_NZ_flatY :
    ‖adjoint (NZ a ζ N) (flatY N) - conj ζ • flatY N‖ = ‖NZ a ζ N (flatY N) - ζ • flatY N‖ := by
  have hy : flipC (flatY N) = flatY N := flipC_flatVec norm_one
  have h : adjoint (NZ a ζ N) (flatY N) - conj ζ • flatY N =
      flipC (NZ a ζ N (flatY N) - ζ • flatY N) := by
    rw [flipC_sub, flipC_smul, ← flipC_NZ_flipC, hy]
  rw [h, norm_flipC]

/-- **Lemma 5.4(c)**, the bound. -/
theorem norm_NZ_flatY_le (ha : 0 < a) (hN : 1 ≤ N) :
    ‖NZ a ζ N (flatY N) - ζ • flatY N‖ ≤ ‖ζ‖ / a * Real.exp a * (√N)⁻¹ := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h : NZ a ζ N (flatY N) - ζ • flatY N =
      (ζ / a) • (ellOp (1 - Real.exp (-a)) N (flatY N) - (a : ℂ) • flatY N) := by
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ ha']; rfl
  rw [h, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_assoc]
  gcongr
  exact norm_ellOp_flatY_le ha.le hN

/-- **Lemma 5.4(c).** -/
theorem exists_flat (ha : 1 ≤ a) (hN : 1 ≤ N) : ∃ y : EuclideanSpace ℂ (Fin N),
    ‖y‖ = 1 ∧ flipC y = y ∧
    ‖NZ a ζ N y - ζ • y‖ ≤ ‖ζ‖ / a * Real.exp a * (√N)⁻¹ ∧
    ‖adjoint (NZ a ζ N) y - conj ζ • y‖ ≤ ‖ζ‖ / a * Real.exp a * (√N)⁻¹ := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  refine ⟨flatY N, norm_flatVec norm_one hN, flipC_flatVec norm_one, norm_NZ_flatY_le ha0 hN, ?_⟩
  rw [norm_adjoint_NZ_flatY]
  exact norm_NZ_flatY_le ha0 hN

/-- **Lemma 5.4**, in the form in which `TwoSided/Conv/ExpNil.lean` uses it. -/
theorem logNilSpec : LogNilSpec := fun a ha N hN ζ => by
  obtain ⟨y, hy⟩ := exists_flat (ζ := ζ) ha hN
  exact ⟨NZ a ζ N, y, NZ_pow_self, isBalanced_flipForm_NZ, norm_NZ_le ha,
    fun s => norm_exp_smul_NZ_le ha s, hy⟩

end Lemma

end TwoSided
