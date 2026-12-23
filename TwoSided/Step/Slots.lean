/-
TwoSided/Step/Slots.lean — the vectors of every slot in the form `F(x,y)[e]_0`.

Paper labels: `one:lem:slots` (Lemma 4.7), `one:eq:slots` (4.4), `one:eq:h` (4.5), `one:eq:factors` (4.1),
`one:eq:w` (4.3), `one:def:step` (Definition 4.3), `subsec:step-form` (Section 4.2).

Paper (`two_sided.tex`), Section 4.2: "For a ∈ K let p_a(z) = Σ_{i<d} ξ_i(a) z^i, where ξ_0,…,ξ_{d-1} are the
coordinate functionals of the chain of (K,t,e) […]; thus a = p_a(t)e."

Lemma 4.7. "In the situation of Definition 4.3, let

  π_j = ∏_{k<j} (u - ω_k z) ∈ ℂ[z,u]   (0 ≤ j < D'),

a homogeneous polynomial of degree j. Then, with the polynomials p_a defined above,

  [a]_j = s_j^{-1} π_j(x,y) p_a(x) [e]_0   (a ∈ K, 0 ≤ j < D').                                      (4.4)

Let φ_j(z) = (1-z) π_j(z,1) for 0 ≤ j < D'. Then

  φ_0 = 1-z,   φ_j ≡ ∏_{k=j}^{D-2} (1 - ω_k z)^{-1} (mod z^d)   (1 ≤ j ≤ D-1),                        (4.5)

in particular φ_{D-1} ≡ 1. Moreover π_{D-1} ≡ Σ_{k<d} z^k u^{D-1-k} and π_j ≡ u^j for j ≥ D, modulo z^d."

Lean.
* `ℂ[z,u]` is `ℂ[X][X]`, with `z = C X` and `u = X`; `π_j` is `slotPoly j` of `TwoSided/Step/Structure.lean`.
* `coordPoly hb a` is `p_a`; `aeval_coordPoly` is `a = p_a(t)e`.
* `slotOne j` is `π_j(z,1)` (`eval_one_slotPoly`), and `phi j` is `φ_j`.
* `IsHomog F N q` says that `F` is homogeneous of degree `N` with `F(z,1) = q(z)`: the coefficient of `u^n` in `F` is
  `q_{N-n} z^{N-n}` for `n ≤ N` and `0` for `n > N`. `isHomog_slotPoly` is "homogeneous of degree `j`", and
  `isHomog_slotPoly_mul` is the same for `π_jπ_k`.
* (4.4): `bracket_eq_evalXY`. (4.5): `phi_zero`, `phi_congr`, `phi_last_congr`. A congruence `φ ≡ ∏ (1 - ω_k z)^{-1}` of
  power series is stated for polynomials: `z^d` divides `φ ∏ (1 - ω_k z) - 1`.
* The last sentence: `slotPoly_last_congr`, `slotPoly_congr_of_ge`; modulo `z^d` is divisibility by `C (X ^ d)`.
-/
import TwoSided.Step.Structure

open Polynomial ContinuousLinearMap Module

noncomputable section

namespace TwoSided

open InvSubset

namespace Step

/-! ### The polynomials `p_a` -/

section CoordPoly

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ}

/-- `p_a(z) = Σ_{i<d} ξ_i(a) z^i` -/
def coordPoly (hb : IsBlock t e d) (a : K) : ℂ[X] := ∑ i : Fin d, C (hb.powBasis.repr a i) * X ^ (i : ℕ)

/-- `a = p_a(t)e` -/
theorem aeval_coordPoly (hb : IsBlock t e d) (a : K) : aeval t (coordPoly hb a) e = a := by
  conv_rhs => rw [← hb.powBasis.sum_repr a]
  rw [coordPoly, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_apply,
    IsBlock.powBasis_apply]

end CoordPoly

/-! ### Homogeneous polynomials in two variables -/

/-- `F ∈ ℂ[z,u]` is homogeneous of degree `N`, and `F(z,1) = q(z)`. -/
structure IsHomog (F : ℂ[X][X]) (N : ℕ) (q : ℂ[X]) : Prop where
  natDegree_le : q.natDegree ≤ N
  coeff_eq : ∀ n, F.coeff n = if n ≤ N then monomial (N - n) (q.coeff (N - n)) else 0

theorem isHomog_one : IsHomog 1 0 1 where
  natDegree_le := by simp
  coeff_eq n := by
    rcases n.eq_zero_or_pos with rfl | h
    · simp
    · rw [ite_eq_right (by omega), coeff_one, ite_eq_right (by omega)]

/-- Multiplication by `u - az` -/
theorem IsHomog.mul_linear {F : ℂ[X][X]} {N : ℕ} {q : ℂ[X]} (h : IsHomog F N q) (a : ℂ) :
    IsHomog (F * (X - C (C a * X))) (N + 1) (q * (1 - C a * X)) where
  natDegree_le := natDegree_mul_le.trans (add_le_add h.natDegree_le (by compute_degree))
  coeff_eq n := by
    have hq (i : ℕ) : (q * (1 - C a * X)).coeff (i + 1) = q.coeff (i + 1) - a * q.coeff i := by
      rw [mul_sub, mul_one, coeff_sub, show q * (C a * X) = C a * (q * X) by ring, coeff_C_mul, coeff_mul_X]
    have hq0 : (q * (1 - C a * X)).coeff 0 = q.coeff 0 := by simp [mul_coeff_zero]
    have hm (i : ℕ) (c : ℂ) : monomial i c * (C a * X) = monomial (i + 1) (a * c) := by
      rw [← mul_assoc, mul_comm _ (C a), C_mul_monomial, monomial_mul_X]
    rw [mul_sub, coeff_sub, coeff_mul_C, h.coeff_eq n]
    cases n with
    | zero =>
      have h0 : q.coeff (N + 1) = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h.natDegree_le)
      simp only [Nat.zero_le, ite_true, Nat.sub_zero, mul_coeff_zero, coeff_X_zero, mul_zero]
      rw [hm, hq, h0, zero_sub, zero_sub, map_neg]
    | succ n =>
      rw [coeff_mul_X, h.coeff_eq n]
      rcases lt_trichotomy n N with h1 | rfl | h1
      · obtain ⟨i, rfl⟩ : ∃ i, N = n + 1 + i := ⟨N - (n + 1), by omega⟩
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
          show n + 1 + i - n = i + 1 by omega, show n + 1 + i - (n + 1) = i by omega,
          show n + 1 + i + 1 - (n + 1) = i + 1 by omega, hm, hq, ← map_sub]
      · rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left le_rfl, Nat.sub_self, Nat.sub_self, hq0]
        simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        simp

/-- A homogeneous polynomial which is `≡ q'(z)` modulo `z^d` for `u = 1` is `≡` the homogenization of `q'`. -/
theorem IsHomog.C_dvd_sub {F G : ℂ[X][X]} {N d : ℕ} {q r : ℂ[X]} (hF : IsHomog F N q) (hG : IsHomog G N r)
    (h : X ^ d ∣ q - r) : C (X ^ d) ∣ F - G := by
  rw [C_dvd_iff_dvd_coeff]
  intro n
  rw [coeff_sub, hF.coeff_eq, hG.coeff_eq]
  split_ifs
  · rw [← map_sub, ← coeff_sub]
    by_cases hd : N - n < d
    · rw [X_pow_dvd_iff.1 h _ hd, map_zero]; exact dvd_zero _
    · rw [← C_mul_X_pow_eq_monomial]
      exact (pow_dvd_pow X (not_lt.1 hd)).mul_left _
  · simp

/-- `F(z,1) = q(z)` -/
theorem IsHomog.eval_one {F : ℂ[X][X]} {N : ℕ} {q : ℂ[X]} (h : IsHomog F N q) : F.eval 1 = q := by
  have hdeg : F.natDegree < N + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_)
    rw [h.coeff_eq, ite_eq_right (by omega)]
  rw [eval_eq_sum_range' hdeg, ← Finset.sum_range_reflect]
  conv_rhs => rw [q.as_sum_range' (N + 1) (Nat.lt_succ_of_le h.natDegree_le)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [h.coeff_eq, ite_eq_left (by omega), one_pow, mul_one, show N - (N + 1 - 1 - i) = i by omega]

end Step

namespace StepParams

open Step

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ}
  (p : StepParams t e d)

/-! ### `π_j(z,1)` and `φ_j` -/

/-- `π_j(z,1) = ∏_{k<j} (1 - ω_k z)` -/
def slotOne (j : ℕ) : ℂ[X] := ∏ k ∈ Finset.range j, (1 - C (p.mult k) * X)

/-- `φ_j(z) = (1 - z) π_j(z,1)` -/
def phi (j : ℕ) : ℂ[X] := (1 - X) * p.slotOne j

theorem slotOne_succ (j : ℕ) : p.slotOne (j + 1) = p.slotOne j * (1 - C (p.mult j) * X) :=
  Finset.prod_range_succ _ _

/-- `π_jπ_k` is homogeneous of degree `j + k`. -/
theorem isHomog_slotPoly_mul (j k : ℕ) :
    IsHomog (p.slotPoly j * p.slotPoly k) (j + k) (p.slotOne j * p.slotOne k) := by
  induction k with
  | zero =>
    rw [slotPoly_zero, mul_one, add_zero, show p.slotOne 0 = 1 by simp [slotOne], mul_one]
    induction j with
    | zero => rw [slotPoly_zero, show p.slotOne 0 = 1 by simp [slotOne]]; exact isHomog_one
    | succ j ih => rw [slotPoly_succ, slotOne_succ]; exact ih.mul_linear _
  | succ k ih =>
    rw [slotPoly_succ, slotOne_succ, ← mul_assoc, ← mul_assoc, ← add_assoc]
    exact ih.mul_linear _

/-- **Lemma 4.7**: `π_j` is homogeneous of degree `j`. -/
theorem isHomog_slotPoly (j : ℕ) : IsHomog (p.slotPoly j) j (p.slotOne j) := by
  simpa [slotOne] using p.isHomog_slotPoly_mul j 0

theorem eval_one_slotPoly (j : ℕ) : (p.slotPoly j).eval 1 = p.slotOne j := (p.isHomog_slotPoly j).eval_one

/-! ### (4.4) -/

/-- `q(x)[e]_0 = [q(t)e]_0` -/
theorem aeval_x_bracket (q : ℂ[X]) (j : ℕ) (b : K) :
    aeval p.x q (bracket j b) = bracket j (aeval t q b) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, map_add, add_apply, add_apply, map_add, hq, hr]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, smul_apply, smul_apply, x_pow_bracket, map_smul]

/-- **(4.4)**: `[a]_j = s_j^{-1} π_j(x,y) p_a(x) [e]_0`, for every `j ≥ 0`. -/
theorem bracket_eq_evalXY (j : ℕ) (a : K) :
    bracket j a = (p.s j : ℂ)⁻¹ • p.evalXY (p.slotPoly j * C (coordPoly p.block a)) (bracket 0 e) := by
  have hs : (p.s j : ℂ) ≠ 0 := by exact_mod_cast (p.s_pos j).ne'
  rw [map_mul, clm_mul_apply, evalXY_C, aeval_x_bracket, aeval_coordPoly, evalXY_slotPoly_bracket, smul_smul,
    inv_mul_cancel₀ hs, one_smul]

/-! ### (4.5) and the congruences for `π_j` -/

/-- **(4.5)**: `φ_0 = 1 - z`. -/
theorem phi_zero : p.phi 0 = 1 - X := by simp [phi, slotOne]

/-- **(4.5)**: `φ_j ≡ ∏_{k=j}^{D-2} (1 - ω_k z)^{-1}` modulo `z^d`, for `1 ≤ j ≤ D-1`. (For `j = 0` it
holds as well.) -/
theorem phi_congr {j : ℕ} (h2 : j ≤ p.D - 1) :
    X ^ d ∣ p.phi j * ∏ k ∈ Finset.Ico j (p.D - 1), (1 - C (p.mult k) * X) - 1 := by
  have hD := p.four_le_D
  have h3 : p.slotOne j * ∏ k ∈ Finset.Ico j (p.D - 1), (1 - C (p.mult k) * X) = p.slotOne (p.D - 1) :=
    Finset.prod_range_mul_prod_Ico _ h2
  have h4 : p.slotOne p.D = p.slotOne (p.D - 1) * (1 - X) := by
    conv_lhs => rw [show p.D = p.D - 1 + 1 by omega, slotOne_succ, mult_last, C_1, one_mul]
  have h5 := p.factors
  rw [← prod_mult] at h5
  rwa [phi, mul_assoc, h3, mul_comm, ← h4]

/-- **(4.5)**: `φ_{D-1} ≡ 1` modulo `z^d`. -/
theorem phi_last_congr : X ^ d ∣ p.phi (p.D - 1) - 1 := by
  have := p.four_le_D
  simpa using p.phi_congr (j := p.D - 1) le_rfl

/-- `π_j(z,1) ≡ 1` modulo `z^d` for `j ≥ D`. -/
theorem slotOne_congr_of_ge {j : ℕ} (h : p.D ≤ j) : X ^ d ∣ p.slotOne j - 1 := by
  have h5 := p.factors
  rw [← prod_mult] at h5
  have h1 : p.slotOne j = p.slotOne p.D := by
    rw [slotOne, ← Finset.prod_range_mul_prod_Ico _ h, Finset.prod_eq_one (s := Finset.Ico _ _), mul_one, slotOne]
    intro k hk
    rw [p.mult_tail (Finset.mem_Ico.1 hk).1]; simp
  rwa [h1]

/-- **Lemma 4.7**, last sentence: `π_{D-1} ≡ Σ_{k<d} z^k u^{D-1-k}` modulo `z^d`. -/
theorem slotPoly_last_congr :
    C (X ^ d) ∣ p.slotPoly (p.D - 1) - ∑ k ∈ Finset.range d, C (X ^ k) * X ^ (p.D - 1 - k) := by
  have hD := p.D_ge
  have hG : IsHomog (∑ k ∈ Finset.range d, C (X ^ k) * X ^ (p.D - 1 - k)) (p.D - 1)
      (∑ k ∈ Finset.range d, X ^ k) := by
    refine ⟨natDegree_sum_le_of_forall_le _ _ fun k hk => ?_, fun n => ?_⟩
    · rw [natDegree_X_pow]; have := Finset.mem_range.1 hk; omega
    · have h1 (k : ℕ) (hk : k ∈ Finset.range d) : (C (X ^ k) * X ^ (p.D - 1 - k) : ℂ[X][X]).coeff n =
          if k = p.D - 1 - n ∧ n ≤ p.D - 1 then X ^ k else 0 := by
        have := Finset.mem_range.1 hk
        rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
        exact if_congr (by omega) rfl rfl
      rw [finsetSum_coeff, Finset.sum_congr rfl h1]
      by_cases hn : n ≤ p.D - 1
      · simp only [hn, and_true, ite_true, finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq', Finset.sum_ite_eq]
        split_ifs <;> simp [monomial_one_right_eq_X_pow]
      · simp [hn]
  refine (p.isHomog_slotPoly _).C_dvd_sub hG ?_
  -- `(1-z)(π_{D-1}(z,1) - Σ_{k<d} z^k) ≡ 0`, and `1-z` is prime to `z^d`
  have h1 : X ^ d ∣ (1 - X) * (p.slotOne (p.D - 1) - ∑ k ∈ Finset.range d, X ^ k) := by
    have h2 : (1 - X : ℂ[X]) * ∑ k ∈ Finset.range d, X ^ k = 1 - X ^ d := mul_neg_geom_sum X d
    rw [mul_sub, h2, show (1 - X) * p.slotOne (p.D - 1) - (1 - X ^ d) = (p.phi (p.D - 1) - 1) + X ^ d by
      rw [phi]; ring]
    exact dvd_add p.phi_last_congr dvd_rfl
  have h3 : IsCoprime (X ^ d : ℂ[X]) (1 - X) := IsCoprime.pow_left ⟨1, 1, by ring⟩
  exact h3.dvd_of_dvd_mul_left h1

/-- **Lemma 4.7**, last sentence: `π_j ≡ u^j` modulo `z^d`, for `j ≥ D`. -/
theorem slotPoly_congr_of_ge {j : ℕ} (h : p.D ≤ j) : C (X ^ d) ∣ p.slotPoly j - X ^ j := by
  have hG : IsHomog (X ^ j) j 1 := by
    refine ⟨by simp, fun n => ?_⟩
    rw [coeff_X_pow]
    rcases lt_trichotomy n j with h1 | rfl | h1
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), coeff_one, ite_eq_right (by omega), map_zero]
    · simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact (p.isHomog_slotPoly _).C_dvd_sub hG (p.slotOne_congr_of_ge h)

end StepParams

end TwoSided
