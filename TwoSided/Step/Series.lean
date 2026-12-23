/-
TwoSided/Step/Series.lean — the three series estimates in part (c) of the proof of Theorem 4.9.

Paper labels: `one:thm:form` (Theorem 4.9), `one:eq:factors` (4.1), `subsec:step-form` (Section 4.2).

Paper (`two_sided.tex`), Section 4.2, proof of Theorem 4.9(c), with ϑ = ‖t‖ < 1, 0 < ϱ ≤ 1-ϑ, r = D-1-j ≥ 1:
"φ_j is congruent modulo z^d to the product of the r power series (1 - ω_ℓ z)^{-1}, j ≤ ℓ ≤ D-2, with
|ω_ℓ| ≤ τ/2. Hence |φ_{j,i}| ≤ binom(r+i-1, i) (τ/2)^i for i < d […]. For 1 ≤ j ≤ D-2 it [the sum Σ_k λ_{jk}] is
at most ϱ^r (1-ϑ)^{-r} ≤ ϱ/(1-ϑ) ≤ ϱ/τ, because ϱ ≤ 1-ϑ, r ≥ 1, and τ ≤ 1-ϑ. Finally, let j = D-1+N with N ≥ 1 be a
slot of the tail. The terms for the slots k = D-1-r with 1 ≤ r ≤ D-2, for which i = N-r, add up to at most

  Σ_{r=1}^N binom(N-1, N-r) ϱ^r ϑ^{N-r} = ϱ (ϱ+ϑ)^{N-1} ≤ ϱ […]."

Here λ_{jk} = λ_{kj} = ϱ^r binom(r+i-1, i) ϑ^i for j = D-1-r with 1 ≤ r ≤ D-2 and k = D-1+r+i with i ≥ 0.

Lean: `norm_coeff_le_choose_mul_pow` (any finite set of at most `r` factors); `pow_mul_sum_choose_mul_pow_le`;
`sum_choose_mul_pow_mul_pow_eq` and `sum_choose_mul_pow_mul_pow_le`. These are statements on polynomials and
numbers only; the blocks and the slots of the paper do not occur.
-/
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open Polynomial

noncomputable section

namespace TwoSided

namespace Step

/-! ### Coefficients of an inverse modulo `z^d` -/

/-- The coefficients of `(1 - ρz)^{-(r+1)}`. -/
lemma coeff_geom_pow (ρ : ℝ) (r i : ℕ) :
    PowerSeries.coeff i ((PowerSeries.mk fun n => ρ ^ n) ^ (r + 1)) = ((r + i).choose i : ℝ) * ρ ^ i := by
  have h : (PowerSeries.mk fun n => ρ ^ n) = PowerSeries.rescale ρ (PowerSeries.mk 1) := by
    ext n; simp [PowerSeries.coeff_rescale]
  rw [h, ← map_pow, PowerSeries.coeff_rescale, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.coeff_mk, Nat.choose_symm_add, mul_comm]

/-- `(1 - ωz) · Σ_n ω^n z^n = 1`. -/
lemma one_sub_mul_geom (ω : ℂ) :
    ((1 - C ω * X : ℂ[X]) : PowerSeries ℂ) * (PowerSeries.mk fun n => ω ^ n) = 1 := by
  ext n
  rcases n with _ | n
  · simp [sub_mul, mul_assoc]
  · simp [sub_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, pow_succ', PowerSeries.coeff_one]

/-- The product of the series `(1 - ω_k z)^{-1}`, `k ∈ s`, is dominated by `(1 - ρz)^{-|s|}`. -/
lemma norm_coeff_prod_geom_le {ι : Type*} (s : Finset ι) (ω : ι → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hω : ∀ k ∈ s, ‖ω k‖ ≤ ρ) (i : ℕ) :
    ‖PowerSeries.coeff i (∏ k ∈ s, PowerSeries.mk fun n => ω k ^ n)‖
      ≤ PowerSeries.coeff i ((PowerSeries.mk fun n => ρ ^ n) ^ s.card) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => simp only [Finset.prod_empty, Finset.card_empty, pow_zero, PowerSeries.coeff_one]
             split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ', PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hω a (Finset.mem_insert_self a s)) _)
      (ih (fun k hk => hω k (Finset.mem_insert_of_mem hk)) _) (norm_nonneg _) (pow_nonneg hρ _)

/-- **First estimate of `one:thm:form` (Theorem 4.9(c)).** If `P · ∏_{k ∈ s} (1 - ω_k z) ≡ 1` modulo
`z^d`, with at most `r` factors, `r ≥ 1`, and `|ω_k| ≤ ρ`, then `|P_i| ≤ binom(r + i - 1, i) ρ^i` for `i < d`. -/
theorem norm_coeff_le_choose_mul_pow {ι : Type*} (s : Finset ι) (ω : ι → ℂ) (P : ℂ[X]) (d r : ℕ)
    (hr : 1 ≤ r) (ρ : ℝ) (hρ : 0 ≤ ρ) (hω : ∀ k ∈ s, ‖ω k‖ ≤ ρ) (hs : s.card ≤ r)
    (hP : X ^ d ∣ P * ∏ k ∈ s, (1 - C (ω k) * X) - 1) {i : ℕ} (hi : i < d) :
    ‖P.coeff i‖ ≤ ((r + i - 1).choose i : ℝ) * ρ ^ i := by
  set G : PowerSeries ℂ := ∏ k ∈ s, PowerSeries.mk fun n => ω k ^ n with hG
  have hinv : ((∏ k ∈ s, (1 - C (ω k) * X) : ℂ[X]) : PowerSeries ℂ) * G = 1 := by
    rw [hG, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => one_sub_mul_geom (ω k)
  obtain ⟨Q, hQ⟩ := hP
  have hPG : (P : PowerSeries ℂ) = G + PowerSeries.X ^ d * ((Q : PowerSeries ℂ) * G) := by
    have h := congrArg (fun p : ℂ[X] => (p : PowerSeries ℂ) * G) hQ
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X, sub_mul, one_mul, mul_assoc, hinv, mul_one] at h
    rw [← h]; ring
  have hc : P.coeff i = PowerSeries.coeff i G := by
    rw [← Polynomial.coeff_coe, hPG, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega),
      add_zero]
  rw [hc]
  refine (norm_coeff_prod_geom_le s ω ρ hρ hω i).trans ?_
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · rw [h0, pow_zero, PowerSeries.coeff_one]
    split_ifs with h
    · simp [h]
    · positivity
  · obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by omega⟩
    rw [hn, coeff_geom_pow]
    gcongr
    omega

/-! ### The two sums -/

/-- **Second estimate of `one:thm:form` (Theorem 4.9(c)),** the sum for a slot `1, …, D-2`. -/
theorem pow_mul_sum_choose_mul_pow_le (ϑ ϱ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hϱ0 : 0 < ϱ)
    (hϱ : ϱ ≤ 1 - ϑ) (r : ℕ) (hr : 1 ≤ r) (M : ℕ) :
    ϱ ^ r * ∑ i ∈ Finset.range M, ((r + i - 1).choose i : ℝ) * ϑ ^ i ≤ ϱ / (1 - ϑ) := by
  have h1 : 0 < 1 - ϑ := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hsum := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) n (r := ϑ)
    (by rwa [Real.norm_of_nonneg hϑ0])
  have hle : ∑ i ∈ Finset.range M, ((n + 1 + i - 1).choose i : ℝ) * ϑ ^ i ≤ 1 / (1 - ϑ) ^ (n + 1) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (sum_le_hasSum (Finset.range M) (fun i _ => by positivity) hsum)
    rw [show n + 1 + i - 1 = i + n by omega, Nat.choose_symm_add]
  calc ϱ ^ (n + 1) * ∑ i ∈ Finset.range M, ((n + 1 + i - 1).choose i : ℝ) * ϑ ^ i
      ≤ ϱ ^ (n + 1) * (1 / (1 - ϑ) ^ (n + 1)) := by gcongr
    _ = (ϱ / (1 - ϑ)) ^ n * (ϱ / (1 - ϑ)) := by rw [mul_one_div, ← div_pow, pow_succ]
    _ ≤ 1 * (ϱ / (1 - ϑ)) := by
        gcongr
        exact pow_le_one₀ (by positivity) ((div_le_one h1).2 hϱ)
    _ = _ := one_mul _

/-- **Third estimate of `one:thm:form` (Theorem 4.9(c)),** the identity for the sum for a slot of
the tail: the binomial theorem. -/
theorem sum_choose_mul_pow_mul_pow_eq (ϑ ϱ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ r ∈ Finset.Icc 1 N, ((N - 1).choose (N - r) : ℝ) * ϱ ^ r * ϑ ^ (N - r) = ϱ * (ϱ + ϑ) ^ (N - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h : Finset.Icc 1 (n + 1) = Finset.Ico (0 + 1) (n + 1 + 1) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h, ← Finset.sum_Ico_add', ← Finset.range_eq_Ico, Nat.add_sub_cancel, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [Nat.add_sub_add_right, Nat.choose_symm hm']
  ring

/-- **Third estimate of `one:thm:form` (Theorem 4.9(c)),** the sum for a slot of the tail. -/
theorem sum_choose_mul_pow_mul_pow_le (ϑ ϱ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϱ0 : 0 < ϱ) (hϱ : ϱ ≤ 1 - ϑ) (N : ℕ)
    (hN : 1 ≤ N) : ∑ r ∈ Finset.Icc 1 N, ((N - 1).choose (N - r) : ℝ) * ϱ ^ r * ϑ ^ (N - r) ≤ ϱ := by
  rw [sum_choose_mul_pow_mul_pow_eq ϑ ϱ N hN]
  exact mul_le_of_le_one_right hϱ0.le (pow_le_one₀ (by positivity) (by linarith))

end Step

end TwoSided
