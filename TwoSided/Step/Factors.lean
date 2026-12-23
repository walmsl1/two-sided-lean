/-
TwoSided/Step/Factors.lean — small factors in conjugate pairs, from which Lemma 4.2 is derived.

Paper labels: `lem:factors` (Lemma 4.2).

This file proves an auxiliary statement of our own, `exists_factors`, which is not in the paper: for every
integer d ≥ 1 and every τ ∈ (0,1] there are an integer ν ≥ d and complex numbers ω_1, …, ω_ν with

  |ω_ℓ| ≤ τ/2 (1 ≤ ℓ ≤ ν),   (1 - z²) ∏_{ℓ=1}^ν (1 - ω_ℓ z)(1 - ω̄_ℓ z) ≡ 1 (mod z^d).

Lemma 4.2 as printed, with one number ω_j for every slot, is `exists_multipliers` in `TwoSided/Step/Def.lean`. It is
derived from `exists_factors`: its numbers are the ω_ℓ and their conjugates. The paper cites Lemma 4.2 and does not
prove it.

Proof. Let r = 2/τ, M = ⌊(d-1)/2⌋, and let N be an integer with N ≥ d + Σ_{j=1}^M r^{2j}. The Taylor polynomial
p(z) = 1 + Σ_{j=1}^M α_j z^{2j} of degree 2M at 0 of the function (1 - z²)^{-1/N} satisfies (1 - z²) p(z)^N ≡ 1
modulo z^{2M+2}, and 0 ≤ α_j ≤ 1/N for j ≥ 1. So p has no zero of modulus less than r and no real zero: its zeros
form pairs of conjugate numbers. Their reciprocals, each taken N times, are the numbers ω_ℓ and ω̄_ℓ.

Lean. The family is indexed by `Fin ν`, and the congruence is divisibility by `X ^ d` in `ℂ[X]`.
* `binCoeff N j` is `α_j`, given by its recursion; `binCoeff_succ_eq` is a formula for it as a product.
* `one_sub_X_mul_binSeries_pow`: `(1 - u) A(u)^N = 1` for `A = Σ α_j u^j`, from the differential equation
  `N(1 - u)A' = A` of formal power series. No fractional power occurs.
* `taylorPoly N M` is `p`; `X_pow_dvd_taylorPoly` is `(1 - z²) p(z)^N ≡ 1` modulo `z^{2M+2}`.
* `exists_conj_factors` splits off one pair of conjugate zeros at a time.
-/
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

open Polynomial

noncomputable section

namespace TwoSided

namespace Step

/-! ### The coefficients `α_j` of `(1 - u)^{-1/N}` -/

/-- The Taylor coefficients `α_j` of `(1 - u)^{-1/N}` at `0`, by their recursion. -/
def binCoeff (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => binCoeff N j * ((N * j + 1) / (N * (j + 1)))

/-- The formula `α_j = (1/(Nj)) ∏_{k=1}^{j-1} (1 + 1/(Nk))`, for `j + 1` in place of `j`. -/
lemma binCoeff_succ_eq (N : ℕ) (hN : 1 ≤ N) (j : ℕ) :
    binCoeff N (j + 1)
      = 1 / (N * (j + 1)) * ∏ k ∈ Finset.range j, (1 + 1 / ((N : ℝ) * (k + 1))) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  induction j with
  | zero => simp [binCoeff]
  | succ j ih =>
    rw [binCoeff, ih, Finset.prod_range_succ]
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    have : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp

lemma binCoeff_pos (N : ℕ) (hN : 1 ≤ N) (j : ℕ) : 0 < binCoeff N j := by
  induction j with
  | zero => simp [binCoeff]
  | succ j ih => rw [binCoeff]; positivity

/-- `α_j ≤ 1/N` for `j ≥ 1`. -/
lemma binCoeff_succ_le (N : ℕ) (hN : 1 ≤ N) (j : ℕ) : binCoeff N (j + 1) ≤ 1 / N := by
  induction j with
  | zero => simp [binCoeff]
  | succ j ih =>
    rw [binCoeff]
    refine (mul_le_of_le_one_right (binCoeff_pos N hN _).le ?_).trans ih
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [div_le_one (by positivity)]
    push_cast
    nlinarith

/-- The binomial series `A(u) = Σ α_j u^j = (1 - u)^{-1/N}`. -/
def binSeries (N : ℕ) : PowerSeries ℝ := PowerSeries.mk (binCoeff N)

/-- The differential equation `N(1 - u)A' = A`. -/
lemma binSeries_ode (N : ℕ) (hN : 1 ≤ N) :
    (N : PowerSeries ℝ) * ((1 - PowerSeries.X) * PowerSeries.derivative (binSeries N))
      = binSeries N := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  ext j
  rw [← map_natCast (PowerSeries.C (R := ℝ)), PowerSeries.coeff_C_mul, sub_mul, one_mul, map_sub]
  rcases j with _ | j
  · simp [binSeries, PowerSeries.coeff_derivative, binCoeff, hN']
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    simp only [binSeries, PowerSeries.coeff_mk]
    rw [binCoeff.eq_2 N (j + 1)]
    have : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- `(1 - u) A(u)^N = 1`. -/
lemma one_sub_X_mul_binSeries_pow (N : ℕ) (hN : 1 ≤ N) :
    (1 - PowerSeries.X) * binSeries N ^ N = 1 := by
  apply PowerSeries.derivative.ext
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have h := binSeries_ode (n + 1) hN
    set A := binSeries (n + 1)
    rw [Derivation.leibniz, PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_X,
      PowerSeries.derivative_one, smul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
    linear_combination A ^ n * h
  · simp [binSeries, binCoeff]

/-! ### The Taylor polynomial `p` -/

/-- `p(z) = 1 + Σ_{j=1}^M α_j z^{2j}`, the Taylor polynomial of degree `2M` of `(1 - z²)^{-1/N}`. -/
def taylorPoly (N M : ℕ) : ℝ[X] := expand ℝ 2 (PowerSeries.trunc (M + 1) (binSeries N))

lemma aeval_taylorPoly (N M : ℕ) (z : ℂ) :
    aeval z (taylorPoly N M)
      = 1 + ∑ j ∈ Finset.range M, (binCoeff N (j + 1) : ℂ) * z ^ (2 * (j + 1)) := by
  rw [taylorPoly, expand_aeval, aeval_def, PowerSeries.eval₂_trunc_eq_sum_range,
    Finset.sum_range_succ']
  simp [binSeries, binCoeff, pow_mul, add_comm]

lemma natDegree_taylorPoly_le (N M : ℕ) : (taylorPoly N M).natDegree ≤ 2 * M := by
  have := PowerSeries.natDegree_trunc_lt (binSeries N) M
  rw [taylorPoly, natDegree_expand]
  omega

lemma coeff_zero_taylorPoly (N M : ℕ) : (taylorPoly N M).coeff 0 = 1 := by
  rw [taylorPoly, coeff_expand (by norm_num)]
  simp [PowerSeries.coeff_trunc, binSeries, binCoeff]

/-- `(1 - z²) p(z)^N ≡ 1` modulo `z^{2M+2}`. -/
lemma X_pow_dvd_taylorPoly (N : ℕ) (hN : 1 ≤ N) (M : ℕ) :
    X ^ (2 * M + 2) ∣ (1 - X ^ 2) * taylorPoly N M ^ N - 1 := by
  have h : (X : ℝ[X]) ^ (M + 1) ∣ (1 - X) * PowerSeries.trunc (M + 1) (binSeries N) ^ N - 1 := by
    rw [X_pow_dvd_iff]
    intro i hi
    have hA : (PowerSeries.X : PowerSeries ℝ) ^ (M + 1) ∣
        (1 - PowerSeries.X) * (PowerSeries.trunc (M + 1) (binSeries N) : PowerSeries ℝ) ^ N - 1 := by
      have h1 : (PowerSeries.X : PowerSeries ℝ) ^ (M + 1) ∣
          (PowerSeries.trunc (M + 1) (binSeries N) : PowerSeries ℝ) - binSeries N := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro k hk
        simp [PowerSeries.coeff_trunc, hk]
      have h2 := (h1.trans (sub_dvd_pow_sub_pow _ _ N)).mul_left (1 - PowerSeries.X)
      rwa [mul_sub, one_sub_X_mul_binSeries_pow N hN] at h2
    have := PowerSeries.X_pow_dvd_iff.1 hA i hi
    rw [← Polynomial.coeff_coe]
    simpa using this
  have := map_dvd (expand ℝ 2) h
  simpa [taylorPoly, ← pow_mul, mul_add] using this

/-- If `N ≥ Σ_{j=1}^M r^{2j}`, then `p` has no zero of modulus less than `r`. -/
lemma le_norm_of_aeval_taylorPoly_eq_zero (N : ℕ) (hN : 1 ≤ N) (M : ℕ) (r : ℝ)
    (hr : ∑ j ∈ Finset.range M, r ^ (2 * (j + 1)) ≤ N) (z : ℂ)
    (hz : aeval z (taylorPoly N M) = 0) : r ≤ ‖z‖ := by
  by_contra! hlt
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [aeval_taylorPoly] at hz
  have hM : (Finset.range M).Nonempty := by
    rw [Finset.nonempty_range_iff]; rintro rfl; simp at hz
  have h1 : (1 : ℝ) = ‖∑ j ∈ Finset.range M, (binCoeff N (j + 1) : ℂ) * z ^ (2 * (j + 1))‖ := by
    rw [← norm_neg, ← eq_neg_of_add_eq_zero_left hz, norm_one]
  have h2 : ‖∑ j ∈ Finset.range M, (binCoeff N (j + 1) : ℂ) * z ^ (2 * (j + 1))‖ < 1 := by
    calc _ ≤ ∑ j ∈ Finset.range M, binCoeff N (j + 1) * ‖z‖ ^ (2 * (j + 1)) := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
          rw [norm_mul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (binCoeff_pos N hN _).le]
      _ < ∑ j ∈ Finset.range M, binCoeff N (j + 1) * r ^ (2 * (j + 1)) := by
          refine Finset.sum_lt_sum_of_nonempty hM fun j _ => ?_
          exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega))
            (binCoeff_pos N hN _)
      _ ≤ ∑ j ∈ Finset.range M, 1 / N * r ^ (2 * (j + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right (binCoeff_succ_le N hN j)
            (pow_nonneg ((norm_nonneg z).trans hlt.le) _)
      _ = 1 / N * ∑ j ∈ Finset.range M, r ^ (2 * (j + 1)) := by rw [Finset.mul_sum]
      _ ≤ 1 / N * N := by gcongr
      _ = 1 := by field_simp
  exact absurd h1 h2.ne'

/-- `p ≥ 1` on the real line, so no zero of `p` is real. -/
lemma im_ne_zero_of_aeval_taylorPoly_eq_zero (N : ℕ) (hN : 1 ≤ N) (M : ℕ) (z : ℂ)
    (hz : aeval z (taylorPoly N M) = 0) : z.im ≠ 0 := by
  intro him
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext rfl (by simpa using him)⟩
  rw [aeval_taylorPoly] at hz
  have h : (1 : ℝ) + ∑ j ∈ Finset.range M, binCoeff N (j + 1) * x ^ (2 * (j + 1)) = 0 := by
    exact_mod_cast hz
  have : 0 ≤ ∑ j ∈ Finset.range M, binCoeff N (j + 1) * x ^ (2 * (j + 1)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (binCoeff_pos N hN _).le
      (by rw [pow_mul]; positivity)
  linarith

/-! ### Factorization into conjugate pairs -/

/-- A real polynomial `p` with `p(0) = 1`, of degree at most `2M`, whose complex zeros are not real and
have modulus at least `r > 0`, is a product of `M` factors `(1 - ωz)(1 - ω̄z)` with `|ω| ≤ 1/r`. -/
lemma exists_conj_factors (r : ℝ) (hr : 0 < r) (M : ℕ) (p : ℝ[X]) (h0 : p.coeff 0 = 1)
    (hdeg : p.natDegree ≤ 2 * M) (him : ∀ z : ℂ, aeval z p = 0 → z.im ≠ 0)
    (hrt : ∀ z : ℂ, aeval z p = 0 → r ≤ ‖z‖) :
    ∃ ω : Fin M → ℂ, (∀ ℓ, ‖ω ℓ‖ ≤ 1 / r) ∧
      p.map (algebraMap ℝ ℂ)
        = ∏ ℓ, ((1 - C (ω ℓ) * X) * (1 - C (starRingEnd ℂ (ω ℓ)) * X)) := by
  induction M generalizing p with
  | zero =>
    refine ⟨Fin.elim0, fun ℓ => ℓ.elim0, ?_⟩
    rw [eq_C_of_natDegree_le_zero (p := p) (by omega), h0]
    simp
  | succ M ih =>
    by_cases hp : p.natDegree = 0
    · refine ⟨fun _ => 0, fun _ => by simp [hr.le], ?_⟩
      rw [eq_C_of_natDegree_eq_zero hp, h0]
      simp
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
      fun h => hp (natDegree_eq_of_degree_eq_some h)
    have hz0 : z ≠ 0 := by rintro rfl; exact him 0 hz rfl
    obtain ⟨q, hq⟩ := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz (him z hz)
    have hquad : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).natDegree = 2 := by compute_degree!
    have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at h0
    -- the quadratic factor of the pair `z, z̄`, over `ℂ`
    have hpair : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).map (algebraMap ℝ ℂ)
        = (1 - C z⁻¹ * X) * (1 - C (starRingEnd ℂ z⁻¹) * X) * C ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : (C z : ℂ[X]) * C z⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hz0, C_1]
      have h2 : (C (starRingEnd ℂ z) : ℂ[X]) * C (starRingEnd ℂ z⁻¹) = 1 := by
        rw [← C_mul, ← map_mul, mul_inv_cancel₀ hz0, map_one, C_1]
      have h3 : (C ((‖z‖ ^ 2 : ℝ) : ℂ) : ℂ[X]) = C z * C (starRingEnd ℂ z) := by
        rw [← C_mul, Complex.mul_conj', Complex.ofReal_pow]
      have h4 : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).map (algebraMap ℝ ℂ)
          = X ^ 2 - (C z + C (starRingEnd ℂ z)) * X + C ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [← C_add, Complex.add_conj]; simp
      rw [h4, h3]
      linear_combination (X * C (starRingEnd ℂ z) - X ^ 2 * (C (starRingEnd ℂ z) *
        C (starRingEnd ℂ z⁻¹))) * h1 + (X * C z - X ^ 2) * h2
    obtain ⟨ω, hω, hprod⟩ := ih (C (‖z‖ ^ 2) * q)
      (by simpa [hq, mul_coeff_zero] using h0)
      (by
        have h := natDegree_mul (ne_zero_of_natDegree_gt (n := 1) (by omega)) hq0 (p :=
          (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]))
        rw [← hq, hquad] at h
        have := natDegree_C_mul_le (‖z‖ ^ 2) q
        omega)
      (fun w hw => him w (by
        have : aeval w q = 0 := by simpa [hz0] using hw
        rw [hq, map_mul, this, mul_zero]))
      (fun w hw => hrt w (by
        have : aeval w q = 0 := by simpa [hz0] using hw
        rw [hq, map_mul, this, mul_zero]))
    refine ⟨Fin.cons z⁻¹ ω, Fin.cases ?_ fun ℓ => by simpa using hω ℓ, ?_⟩
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hprod, hq, Polynomial.map_mul, hpair, Polynomial.map_mul, map_C]
      simp only [Complex.coe_algebraMap, mul_assoc]
    · rw [Fin.cons_zero, norm_inv, one_div]
      exact inv_anti₀ hr (hrt z hz)

/-! ### The theorem -/

/-- An auxiliary form of Lemma 4.2, with pairs of conjugates. For every `d ≥ 1` and every `τ ∈ (0, 1]` there are
`ν ≥ d` and complex numbers `ω_1, …, ω_ν` with `|ω_ℓ| ≤ τ/2` and
`(1 - z²) ∏_ℓ (1 - ω_ℓ z)(1 - ω̄_ℓ z) ≡ 1` modulo `z^d`. -/
theorem exists_factors (d : ℕ) (_hd : 1 ≤ d) (τ : ℝ) (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1) :
    ∃ (ν : ℕ) (ω : Fin ν → ℂ), d ≤ ν ∧ (∀ ℓ, ‖ω ℓ‖ ≤ τ / 2) ∧
      X ^ d ∣ (1 - X ^ 2) * ∏ ℓ, ((1 - C (ω ℓ) * X) * (1 - C (starRingEnd ℂ (ω ℓ)) * X)) - 1 := by
  rcases Nat.lt_or_ge 2 d with hd3 | hd2
  swap
  · refine ⟨d, fun _ => 0, le_rfl, fun _ => by simpa using (half_pos hτ0).le, ?_⟩
    simpa using pow_dvd_pow (X : ℂ[X]) hd2
  obtain ⟨M, hM⟩ : ∃ M, M = (d - 1) / 2 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by omega
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ j ∈ Finset.range M, (2 / τ) ^ (2 * (j + 1)))
  have hN : 1 ≤ n + d := by omega
  obtain ⟨ω, hω, hp⟩ := exists_conj_factors (2 / τ) (by positivity) M (taylorPoly (n + d) M)
    (coeff_zero_taylorPoly _ _) (natDegree_taylorPoly_le _ _)
    (im_ne_zero_of_aeval_taylorPoly_eq_zero _ hN M)
    (le_norm_of_aeval_taylorPoly_eq_zero _ hN M _ (hn.trans (by push_cast; linarith)))
  -- each of `ω_1, …, ω_M` occurs `N = n + d` times
  refine ⟨M * (n + d), fun ℓ => ω (finProdFinEquiv.symm ℓ).1, by nlinarith,
    fun ℓ => (hω _).trans (by rw [one_div_div]), ?_⟩
  have hprod : ∏ ℓ : Fin (M * (n + d)), ((1 - C (ω (finProdFinEquiv.symm ℓ).1) * X) *
      (1 - C (starRingEnd ℂ (ω (finProdFinEquiv.symm ℓ).1)) * X))
      = (taylorPoly (n + d) M).map (algebraMap ℝ ℂ) ^ (n + d) := by
    rw [hp, ← Finset.prod_pow, Equiv.prod_comp finProdFinEquiv.symm (fun x : Fin M × Fin (n + d) =>
      (1 - C (ω x.1) * X) * (1 - C (starRingEnd ℂ (ω x.1)) * X)), Fintype.prod_prod_type]
    simp
  rw [hprod]
  have h := map_dvd (mapRingHom (algebraMap ℝ ℂ)) (X_pow_dvd_taylorPoly (n + d) hN M)
  simp only [coe_mapRingHom, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_one, map_X] at h
  exact (pow_dvd_pow _ (by omega)).trans h

end Step

end TwoSided
