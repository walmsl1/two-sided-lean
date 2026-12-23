/-
TwoSided/Step/Form.lean — a form on the step with a tail.

Paper labels: `one:thm:form` (Theorem 4.9), `one:eq:Omega` (4.6), `one:lem:slots` (Lemma 4.7),
`one:lem:normalform` (Lemma 4.8), `one:eq:h` (4.5), `one:eq:slots` (4.4), `one:def:step` (Definition 4.3),
`one:cor:P` (Corollary 4.10), `lem:hankel` (Lemma 2.3), `lem:formnorm` (Lemma 2.5), `lem:seplevel` (Lemma 4.6), `subsec:step-form` (Section 4.2).

Paper (`two_sided.tex`), Section 4.2, Theorem 4.9 (a form on the step with a tail). "Let the step be as in
Definition 4.3 with m ≥ D and ϱ ≤ 1 - ‖t‖. Let β_K be a bilinear form on K which is balanced for t, with symbol ψ (so
ψ_k = 0 for k ≥ d), and let Ω = Ω_1 + Ω_2 : 𝓜 → ℂ, where

  Ω_1(z^i u^n) = (-1)^n ψ_{i+n},
  Ω_2(z^i u^n) = s_{D-1}² ψ_i if n = 2D-2,   -s_{D-1}² ψ_{i+1} if n = 2D-1,   0 otherwise.              (4.6)

Let β^0 = β^0_Ω and β = β^ε_Ω be the forms of Lemma 4.8, for the number ε of the step.
 (a) For a,b ∈ K and slots j ≤ k, with φ_{j,i} the coefficient of z^i in the polynomial φ_j of Lemma 4.7:
       β^0([a]_j,[b]_k) = β_K(a,b)                                    if j = k = 0 or j = k = D-1,
                          ϱ^{D-1-j} (2/τ)^i φ_{j,i} β_K(t^i a,b)      if j < D-1 < k and i := j+k-2(D-1) ≥ 0,
                          0                                           otherwise.
 (b) β^0(Va,Vb) = β_K(a,b) for all a,b ∈ K.
 (c) ‖β^0‖ ≤ (1+4ϱ/τ)‖β_K‖.
 (d) β is balanced for S, and ‖β-β^0‖ = ε‖γ_Ω‖. Hence ‖β‖ ≤ (1+4ϱ/τ)‖β_K‖ + ε‖γ_Ω‖ and
     |β(Va,Vb) - β_K(a,b)| ≤ ε‖γ_Ω‖‖a‖‖b‖ for all a,b ∈ K."

Lean (in the namespace `TwoSided.StepParams`).
* `Ωone`, `Ωtwo`, `Ωform` are `Ω_1`, `Ω_2`, `Ω`; they take the symbol `ψ : ℕ → ℂ`, which is `symbolOf βK t e`.
  `stepForm βK ε` is `β^ε_Ω`, and `stepGamma βK` is `γ_Ω`.
* `ϱ ≤ 1 - ‖t‖` is a hypothesis of (c), and through (c) of the bound for `‖β‖` in (d), only.
* (a): `stepForm_zero_first`, `stepForm_zero_last`, `stepForm_zero_tail`, `stepForm_zero_of_lt`,
  `stepForm_zero_tail_tail`; all of them come from the one formula `stepForm_zero_bracket`.
* (b): `stepForm_zero_V`. (c): `formNorm_stepForm_zero_le`.
* (d): `isBalanced_stepForm`, `formNorm_stepForm_sub`, `formNorm_stepForm_le`, `norm_stepForm_V_sub_le`.
* The proof of (c) uses Lemma 2.5(a) once, for all pairs of slots together, as in the paper.
-/
import TwoSided.Step.Slots
import TwoSided.Step.NormalForm
import TwoSided.Step.Series
import TwoSided.Basic.FormNorm

open Polynomial ContinuousLinearMap Module

noncomputable section

namespace TwoSided

open InvSubset

namespace StepParams

open Step

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ}
  (p : StepParams t e d)

/-! ### The function `Ω` -/

/-- `Ω_1(z^i u^n) = (-1)^n ψ_{i+n}` -/
def Ωone (ψ : ℕ → ℂ) (i n : ℕ) : ℂ := (-1) ^ n * ψ (i + n)

/-- `Ω_2(z^i u^n) = s_{D-1}² ψ_i` for `n = 2D-2`, `-s_{D-1}² ψ_{i+1}` for `n = 2D-1`, and `0` otherwise. -/
def Ωtwo (ψ : ℕ → ℂ) (i n : ℕ) : ℂ :=
  if n = 2 * p.D - 2 then (p.s (p.D - 1) : ℂ) ^ 2 * ψ i
  else if n = 2 * p.D - 1 then -((p.s (p.D - 1) : ℂ) ^ 2 * ψ (i + 1)) else 0

/-- **(4.6)**: `Ω = Ω_1 + Ω_2`. -/
def Ωform (ψ : ℕ → ℂ) (i n : ℕ) : ℂ := Ωone ψ i n + p.Ωtwo ψ i n

/-- **The form `β = β^ε_Ω`** of Theorem 4.9; `β^0` is `stepForm βK 0`. -/
def stepForm (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (ε : ℝ) : p.Space →ₗ[ℂ] p.Space →ₗ[ℂ] ℂ :=
  normalForm p.fBasis ε (p.Ωform (symbolOf βK t e))

/-- **The form `γ_Ω`** of Theorem 4.9; it does not depend on `ε`. -/
def stepGamma (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) : p.Space →ₗ[ℂ] p.Space →ₗ[ℂ] ℂ :=
  gammaForm p.fBasis (p.Ωform (symbolOf βK t e))

variable {p}

theorem d_lt_D' : d < p.D' := by have := p.D_ge; have := p.D_le_D'; omega

/-- `Ω_1(F) = ψ(F(z,-z))` -/
theorem functional_Ωone {ψ : ℕ → ℂ} (hψ : ∀ m, d ≤ m → ψ m = 0) (F : ℂ[X][X]) :
    functional d p.D' (Ωone ψ) F = symbolEval ψ (F.eval (-X)) := by
  have h : functional d p.D' (Ωone ψ) =
      (symbolEval ψ).comp ((Polynomial.leval (-X : ℂ[X])).restrictScalars ℂ) := by
    refine linearMap_ext_monomial fun i n a => ?_
    have h1 : (monomial n (monomial i a) : ℂ[X][X]).eval (-X) = monomial (i + n) ((-1) ^ n * a) := by
      rw [eval_monomial, neg_pow, ← mul_assoc, mul_comm (monomial i a), mul_assoc, monomial_mul_X_pow,
        show ((-1 : ℂ[X]) ^ n) = C ((-1) ^ n) by simp, C_mul_monomial]
    rw [functional_monomial, LinearMap.comp_apply, LinearMap.restrictScalars_apply, leval_apply, h1,
      symbolEval_monomial, cutOff, Ωone]
    split_ifs with h2
    · ring
    · have := d_lt_D' (p := p)
      rw [hψ (i + n) (by rw [not_and_or] at h2; omega)]; simp
  exact LinearMap.congr_fun h F

/-- `Ω_2(F) = s_{D-1}² ψ(F_{2D-2} - zF_{2D-1})`, where `F = Σ_n F_n(z)u^n`; here `2D-1 < D'`. -/
theorem functional_Ωtwo (hm : p.D ≤ p.m) {ψ : ℕ → ℂ} (hψ : ∀ m, d ≤ m → ψ m = 0) (F : ℂ[X][X]) :
    functional d p.D' (p.Ωtwo ψ) F =
      (p.s (p.D - 1) : ℂ) ^ 2 * symbolEval ψ (F.coeff (2 * p.D - 2) - X * F.coeff (2 * p.D - 1)) := by
  have hD := p.four_le_D
  have hD' : 2 * p.D ≤ p.D' := by rw [D'_eq]; omega
  have h : functional d p.D' (p.Ωtwo ψ) = (p.s (p.D - 1) : ℂ) ^ 2 • (symbolEval ψ).comp
      ((lcoeff ℂ[X] (2 * p.D - 2)).restrictScalars ℂ -
        (LinearMap.mulLeft ℂ (X : ℂ[X])).comp ((lcoeff ℂ[X] (2 * p.D - 1)).restrictScalars ℂ)) := by
    refine linearMap_ext_monomial fun i n a => ?_
    rw [functional_monomial, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, lcoeff_apply, lcoeff_apply,
      LinearMap.mulLeft_apply, coeff_monomial, coeff_monomial, smul_eq_mul, cutOff, Ωtwo]
    by_cases h1 : n = 2 * p.D - 2
    · have h2 : ¬ n = 2 * p.D - 1 := by omega
      have h3 : n < p.D' := by omega
      simp only [ite_eq_left h1, ite_eq_right h2, mul_zero, sub_zero, symbolEval_monomial, h3, and_true]
      split_ifs with h4
      · ring
      · rw [hψ i (not_lt.1 h4)]; ring
    · by_cases h2 : n = 2 * p.D - 1
      · have h3 : n < p.D' := by omega
        simp only [ite_eq_right h1, ite_eq_left h2, X_mul_monomial, zero_sub, map_neg, symbolEval_monomial, h3,
          and_true]
        split_ifs with h4
        · ring
        · rw [hψ (i + 1) (by omega)]; ring
      · simp [h1, h2]
  exact LinearMap.congr_fun h F

/-- `u + z` divides `π_j` for `j ≥ 1`. -/
theorem eval_neg_slotPoly {j : ℕ} (hj : 1 ≤ j) : (p.slotPoly j).eval (-X) = 0 := by
  rw [slotPoly, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.2 hj) (by simp)

/-- For `F` homogeneous of degree `N ≥ 2D-2` and `i = N - (2D-2)`: `F_{2D-2} - zF_{2D-1} = c z^i`, where `c` is the
coefficient of `z^i` in `(1-z)F(z,1)`. -/
theorem coeff_sub_X_mul_coeff {F : ℂ[X][X]} {N M : ℕ} {q : ℂ[X]} (h : IsHomog F N q) (i : ℕ) (hN : N = M + i) :
    F.coeff M - X * F.coeff (M + 1) = monomial i (((1 - X) * q).coeff i) := by
  rw [h.coeff_eq, h.coeff_eq, ite_eq_left (by omega), sub_mul, one_mul, coeff_sub]
  cases i with
  | zero => rw [ite_eq_right (by omega), show N - M = 0 by omega]; simp
  | succ i =>
    rw [ite_eq_left (by omega), show N - M = i + 1 by omega, show N - (M + 1) = i by omega, X_mul_monomial,
      ← map_sub, coeff_X_mul]

/-- `ψ(c z^i p_a p_b) = c β_K(t^i a, b)` -/
theorem symbolEval_coordPoly {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced βK t) (i : ℕ) (c : ℂ) (a b : K) :
    symbolEval (symbolOf βK t e) (monomial i c * (coordPoly p.block a * coordPoly p.block b)) =
      c * βK ((t ^ i) a) b := by
  have h := hβ.apply_aeval_aeval (e := e) (X ^ i * coordPoly p.block a) (coordPoly p.block b)
  rw [map_mul, clm_mul_apply, aeval_coordPoly, aeval_coordPoly, map_pow, aeval_X] at h
  rw [h, show monomial i c * (coordPoly p.block a * coordPoly p.block b) =
      c • (X ^ i * coordPoly p.block a * coordPoly p.block b) by
    rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]; ring, map_smul, smul_eq_mul]

/-! ### Part (a) -/

/-- The proof of **Theorem 4.9(a)** up to the distinction of cases. For all slots `j`, `k`, the value
`β^0([a]_j,[b]_k)` is the sum of the contribution of `Ω_1`, which is `β_K(a,b)` for `j = k = 0` and `0` otherwise, and
of that of `Ω_2`, which is `s_{D-1}²/(s_js_k)` times the coefficient of `z^i` in `(1-z)π_j(z,1)π_k(z,1)` times
`β_K(t^i a,b)` if `i = j+k-2(D-1) ≥ 0`, and `0` otherwise. -/
theorem stepForm_zero_bracket (hm : p.D ≤ p.m) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced βK t) (j k : ℕ)
    (a b : K) : p.stepForm βK 0 (bracket j a) (bracket k b) =
      (if j = 0 ∧ k = 0 then βK a b else 0) +
      if 2 * (p.D - 1) ≤ j + k then
        ((p.s j : ℂ)⁻¹ * (p.s k : ℂ)⁻¹ * (p.s (p.D - 1) : ℂ) ^ 2) *
          (((1 - X) * (p.slotOne j * p.slotOne k)).coeff (j + k - 2 * (p.D - 1)) *
            βK ((t ^ (j + k - 2 * (p.D - 1))) a) b) else 0 := by
  have hD := p.four_le_D
  have hψ (m : ℕ) (h : d ≤ m) : symbolOf βK t e m = 0 := IsBalanced.symbolOf_eq_zero p.block h
  set q := coordPoly p.block a * coordPoly p.block b with hq
  have h0 : p.slotPoly j * C (coordPoly p.block a) * (p.slotPoly k * C (coordPoly p.block b)) =
      p.slotPoly j * p.slotPoly k * C q := by rw [hq, C_mul]; ring
  have hadd (F : ℂ[X][X]) : functional d p.D' (p.Ωform (symbolOf βK t e)) F =
      functional d p.D' (Ωone (symbolOf βK t e)) F + functional d p.D' (p.Ωtwo (symbolOf βK t e)) F := by
    rw [← LinearMap.add_apply]
    refine LinearMap.congr_fun (linearMap_ext_monomial fun i n a => ?_) F
    rw [LinearMap.add_apply, functional_monomial, functional_monomial, functional_monomial, cutOff, cutOff, cutOff]
    split_ifs
    · rw [Ωform]; ring
    · ring
  rw [stepForm, Complex.ofReal_zero, bracket_eq_evalXY, p.bracket_eq_evalXY k, map_smul, map_smul,
    LinearMap.smul_apply, normalForm_zero_evalXY, h0, hadd, functional_Ωone hψ, functional_Ωtwo hm hψ, smul_eq_mul,
    smul_eq_mul, coeff_mul_C, coeff_mul_C, eval_mul, eval_mul, eval_C]
  have h1 : (p.s k : ℂ)⁻¹ * ((p.s j : ℂ)⁻¹ * symbolEval (symbolOf βK t e)
      ((p.slotPoly j).eval (-X) * (p.slotPoly k).eval (-X) * q)) = if j = 0 ∧ k = 0 then βK a b else 0 := by
    split_ifs with h
    · rw [h.1, h.2]
      have := symbolEval_coordPoly (p := p) hβ 0 1 a b
      simpa using this
    · rcases (by omega : 1 ≤ j ∨ 1 ≤ k) with h2 | h2 <;> simp [eval_neg_slotPoly h2]
  rw [mul_add, mul_add, h1]
  congr 1
  rw [← mul_assoc X, ← sub_mul, show 2 * p.D - 1 = 2 * p.D - 2 + 1 by omega]
  split_ifs with h
  · rw [coeff_sub_X_mul_coeff (p.isHomog_slotPoly_mul j k) (j + k - 2 * (p.D - 1)) (by omega),
      symbolEval_coordPoly (p := p) hβ]
    ring
  · rw [(p.isHomog_slotPoly_mul j k).coeff_eq, (p.isHomog_slotPoly_mul j k).coeff_eq, ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp

/-- `β^0` is symmetric. -/
theorem stepForm_symm (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (ε : ℝ) (v w : p.Space) :
    p.stepForm βK ε v w = p.stepForm βK ε w v := normalForm_symm _ _ _ v w

/-- Coefficients below `d` do not see a factor which is `≡ 1` modulo `z^d`. -/
theorem coeff_mul_of_congr {q r : ℂ[X]} (h : X ^ d ∣ r - 1) {i : ℕ} (hi : i < d) :
    (q * r).coeff i = q.coeff i := by
  have h1 := X_pow_dvd_iff.1 (h.mul_left q) i hi
  rwa [mul_sub, mul_one, coeff_sub, sub_eq_zero] at h1

/-- **Theorem 4.9(a)**, first line, `j = k = 0`. -/
theorem stepForm_zero_first (hm : p.D ≤ p.m) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced βK t) (a b : K) :
    p.stepForm βK 0 (bracket 0 a) (bracket 0 b) = βK a b := by
  have := p.four_le_D
  rw [stepForm_zero_bracket hm hβ, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega), add_zero]

/-- **Theorem 4.9(a)**, first line, `j = k = D-1`. -/
theorem stepForm_zero_last (hm : p.D ≤ p.m) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced βK t) (a b : K) :
    p.stepForm βK 0 (bracket (p.D - 1) a) (bracket (p.D - 1) b) = βK a b := by
  have := p.four_le_D
  have hs : (p.s (p.D - 1) : ℂ) ≠ 0 := by exact_mod_cast (p.s_pos _).ne'
  have h1 : ((1 - X) * (p.slotOne (p.D - 1) * p.slotOne (p.D - 1))).coeff 0 = 1 := by
    simp [mul_coeff_zero, slotOne, coeff_zero_prod]
  rw [stepForm_zero_bracket hm hβ, ite_eq_right (by omega), ite_eq_left (by omega),
    show p.D - 1 + (p.D - 1) - 2 * (p.D - 1) = 0 by omega, h1]
  field_simp
  simp

/-- **Theorem 4.9(a)**, third line, the pairs with `j + k < 2(D-1)`, other than `(0,0)`. -/
theorem stepForm_zero_of_lt (hm : p.D ≤ p.m) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced βK t) {j k : ℕ}
    (h0 : ¬(j = 0 ∧ k = 0)) (h : j + k < 2 * (p.D - 1)) (a b : K) :
    p.stepForm βK 0 (bracket j a) (bracket k b) = 0 := by
  rw [stepForm_zero_bracket hm hβ, ite_eq_right h0, ite_eq_right (by omega), add_zero]

/-- **Theorem 4.9(a)**, third line, the pairs with `D-1 ≤ j` and `D-1 < k`. -/
theorem stepForm_zero_tail_tail (hm : p.D ≤ p.m) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced βK t) {j k : ℕ}
    (hj : p.D - 1 ≤ j) (hk : p.D - 1 < k) (a b : K) :
    p.stepForm βK 0 (bracket j a) (bracket k b) = 0 := by
  have hD := p.four_le_D
  rw [stepForm_zero_bracket hm hβ, ite_eq_right (by omega), ite_eq_left (by omega), zero_add]
  by_cases hi : j + k - 2 * (p.D - 1) < d
  · have h1 : ((1 - X) * (p.slotOne j * p.slotOne k)).coeff (j + k - 2 * (p.D - 1)) = 0 := by
      rw [← mul_assoc, coeff_mul_of_congr (p.slotOne_congr_of_ge (by omega)) hi]
      rcases hj.eq_or_lt with rfl | hj
      · have h2 := X_pow_dvd_iff.1 p.phi_last_congr _ hi
        rwa [coeff_sub, coeff_one, ite_eq_right (by omega), sub_zero] at h2
      · rw [coeff_mul_of_congr (p.slotOne_congr_of_ge (by omega)) hi, coeff_sub, coeff_one, coeff_X,
          ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
    rw [h1]; simp
  · rw [pow_eq_zero_of_le (not_lt.1 hi) p.block.2.2.1]; simp

/-- `s_{D-1} = s_j (ϱτ/2)^{D-1-j}` for `j ≤ D-1`. -/
theorem s_last_eq {j : ℕ} (r : ℕ) (h : j + r = p.D - 1) : p.s (p.D - 1) = p.s j * (p.ϱ * (p.τ / 2)) ^ r := by
  have hD := p.four_le_D
  rw [← h, s, Finset.prod_range_add, Finset.prod_congr rfl fun k hk => p.ϰ_of_le (j := j + k) (by
    have := Finset.mem_range.1 hk; omega)]
  simp [s]

/-- `s_{D-1+n} = s_{D-1} (τ/2)^n`. -/
theorem s_tail_eq (n : ℕ) : p.s (p.D - 1 + n) = p.s (p.D - 1) * (p.τ / 2) ^ n := by
  rw [s, Finset.prod_range_add, Finset.prod_congr rfl fun k hk => p.ϰ_of_ge (j := p.D - 1 + k) (by omega)]
  rw [Finset.prod_const, Finset.card_range, s]

/-- **Theorem 4.9(a)**, second line: for `j < D-1 < k` and `i = j+k-2(D-1) ≥ 0`,
`β^0([a]_j,[b]_k) = ϱ^{D-1-j} (2/τ)^i φ_{j,i} β_K(t^i a,b)`. -/
theorem stepForm_zero_tail (hm : p.D ≤ p.m) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced βK t) {j k i : ℕ}
    (hj : j < p.D - 1) (hk : p.D - 1 < k) (hi : j + k = 2 * (p.D - 1) + i) (a b : K) :
    p.stepForm βK 0 (bracket j a) (bracket k b) =
      ((p.ϱ ^ (p.D - 1 - j) * (2 / p.τ) ^ i : ℝ) : ℂ) * (p.phi j).coeff i * βK ((t ^ i) a) b := by
  have hD := p.four_le_D
  rw [stepForm_zero_bracket hm hβ, ite_eq_right (by omega), ite_eq_left (by omega), zero_add,
    show j + k - 2 * (p.D - 1) = i by omega]
  by_cases hid : i < d
  · obtain ⟨r, hr⟩ : ∃ r, j + r = p.D - 1 := ⟨p.D - 1 - j, by omega⟩
    have h1 : (p.s j)⁻¹ * (p.s k)⁻¹ * p.s (p.D - 1) ^ 2 = p.ϱ ^ r * (2 / p.τ) ^ i := by
      have h2 := p.s_pos j
      have h3 := p.s_pos (p.D - 1)
      have h4 := p.τ_pos
      have h5 : p.s k = p.s (p.D - 1) * (p.τ / 2) ^ (r + i) := by
        rw [← s_tail_eq, show p.D - 1 + (r + i) = k by omega]
      have h6 : p.s j * (p.ϱ * (p.τ / 2)) ^ r = p.s (p.D - 1) := (s_last_eq r hr).symm
      rw [h5, pow_add, div_pow 2, div_pow p.τ 2 i]
      rw [mul_pow] at h6
      field_simp
      rw [← h6]; ring
    rw [← mul_assoc (1 - X), coeff_mul_of_congr (p.slotOne_congr_of_ge (by omega)) hid,
      show p.D - 1 - j = r by omega, ← h1, phi]
    push_cast
    ring
  · rw [pow_eq_zero_of_le (not_lt.1 hid) p.block.2.2.1]; simp

/-! ### Part (b) -/

/-- **Theorem 4.9(b)**: `β^0(Va,Vb) = β_K(a,b)`. -/
theorem stepForm_zero_V (hm : p.D ≤ p.m) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced βK t) (a b : K) :
    p.stepForm βK 0 (p.V a) (p.V b) = βK a b := by
  have hD := p.four_le_D
  have h2 : (((√2 : ℝ) : ℂ)⁻¹) * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [V_apply, V_apply]
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
  rw [stepForm_zero_first hm hβ, stepForm_zero_last hm hβ, stepForm_zero_of_lt hm hβ (by omega) (by omega),
    stepForm_zero_of_lt hm hβ (by omega) (by omega)]
  linear_combination (2 * βK a b) * h2

/-! ### Part (c) -/

section Norm

/-- The bound for `|φ_{j,i}| (2/τ)^i ‖t^i‖`: for `j ≥ 1` it is `binom(r+i-1, i) ϑ^i`, where `r = D-1-j` and `ϑ = ‖t‖`;
for `j = 0`, where `φ_0 = 1 - z`, it is `1`, `2/τ`, `0, 0, …` -/
def coeffBound (p : StepParams t e d) (j i : ℕ) : ℝ :=
  if j = 0 then (if i = 0 then 1 else if i = 1 then 2 / p.τ else 0)
  else ((p.D - 1 - j + i - 1).choose i : ℝ) * ‖t‖ ^ i

/-- The numbers `λ_{jk}` for `j < D-1 < k`: `ϱ^r` times `coeffBound`, and `0` if `j + k < 2(D-1)`. -/
def tailBound (p : StepParams t e d) (j k : ℕ) : ℝ :=
  if 2 * (p.D - 1) ≤ j + k then p.ϱ ^ (p.D - 1 - j) * coeffBound p j (j + k - 2 * (p.D - 1)) else 0

theorem coeffBound_nonneg (j i : ℕ) : 0 ≤ coeffBound p j i := by
  have := p.τ_pos
  unfold coeffBound
  split_ifs <;> positivity

theorem tailBound_nonneg (j k : ℕ) : 0 ≤ tailBound p j k := by
  have := p.ϱ_pos
  have := coeffBound_nonneg (p := p) j (j + k - 2 * (p.D - 1))
  unfold tailBound
  split_ifs <;> positivity

/-- `|φ_{j,i}| (2/τ)^i ‖t^i a‖ ≤ coeffBound j i ‖a‖` for `i < d` -/
theorem norm_coeff_phi_mul_le {j i : ℕ} (hj : j < p.D - 1) (hi : i < d) (a : K) :
    (2 / p.τ) ^ i * ‖(p.phi j).coeff i‖ * ‖(t ^ i) a‖ ≤ coeffBound p j i * ‖a‖ := by
  have h0 := p.τ_pos
  have ht : ‖(t ^ i) a‖ ≤ ‖t‖ ^ i * ‖a‖ := by
    rcases i.eq_zero_or_pos with rfl | hi0
    · simp
    · exact ((t ^ i).le_opNorm a).trans (mul_le_mul_of_nonneg_right (norm_pow_le' t hi0) (norm_nonneg a))
  have ht' : ‖(t ^ i) a‖ ≤ ‖a‖ :=
    ht.trans (mul_le_of_le_one_left (norm_nonneg a) (pow_le_one₀ (norm_nonneg t) p.norm_t_lt.le))
  unfold coeffBound
  split_ifs with h1 h2 h3
  · subst h1 h2
    simp [phi_zero]
  · subst h1 h3
    simpa [phi_zero, coeff_one] using mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2 / p.τ)
  · subst h1
    have : (1 - X : ℂ[X]).coeff i = 0 := by
      rw [coeff_sub, coeff_one, coeff_X, ite_eq_right h2, ite_eq_right (Ne.symm h3), sub_zero]
    rw [phi_zero, this]; simp
  · have h4 := norm_coeff_le_choose_mul_pow (Finset.Ico j (p.D - 1)) p.mult (p.phi j) d (p.D - 1 - j)
      (by omega) (p.τ / 2) (by positivity)
      (fun k hk => p.norm_mult_le (by have := Finset.mem_Ico.1 hk; omega) (by have := Finset.mem_Ico.1 hk; omega))
      (by simp) (p.phi_congr hj.le) hi
    calc _ ≤ (2 / p.τ) ^ i * (((p.D - 1 - j + i - 1).choose i : ℝ) * (p.τ / 2) ^ i) * (‖t‖ ^ i * ‖a‖) := by
          gcongr
      _ = ((2 / p.τ) * (p.τ / 2)) ^ i * (((p.D - 1 - j + i - 1).choose i : ℝ) * ‖t‖ ^ i * ‖a‖) := by
          rw [mul_pow]; ring
      _ = _ := by rw [show 2 / p.τ * (p.τ / 2) = 1 by field_simp, one_pow, one_mul]

variable [FiniteDimensional ℂ K]

/-- `|β^0([a]_j,[b]_k)| ≤ λ_{jk}‖β_K‖‖a‖‖b‖` for `j < D-1 < k` -/
theorem norm_stepForm_zero_tail_le (hm : p.D ≤ p.m) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced βK t) {j k : ℕ}
    (hj : j < p.D - 1) (hk : p.D - 1 < k) (a b : K) :
    ‖p.stepForm βK 0 (bracket j a) (bracket k b)‖ ≤ tailBound p j k * formNorm βK * ‖a‖ * ‖b‖ := by
  have h0 := p.τ_pos
  have h1 := p.ϱ_pos
  have hF := formNorm_nonneg βK
  have hR : 0 ≤ tailBound p j k * formNorm βK * ‖a‖ * ‖b‖ := by
    have := tailBound_nonneg (p := p) j k; positivity
  by_cases h : 2 * (p.D - 1) ≤ j + k
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h
    rw [stepForm_zero_tail hm hβ hj hk hi]
    by_cases hid : i < d
    · rw [tailBound, ite_eq_left h, show j + k - 2 * (p.D - 1) = i by omega, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      calc _ ≤ p.ϱ ^ (p.D - 1 - j) * (2 / p.τ) ^ i * ‖(p.phi j).coeff i‖ *
            (formNorm βK * ‖(t ^ i) a‖ * ‖b‖) := by gcongr; exact norm_apply_le_formNorm _ _ _
        _ = p.ϱ ^ (p.D - 1 - j) * ((2 / p.τ) ^ i * ‖(p.phi j).coeff i‖ * ‖(t ^ i) a‖) *
            (formNorm βK * ‖b‖) := by ring
        _ ≤ p.ϱ ^ (p.D - 1 - j) * (coeffBound p j i * ‖a‖) * (formNorm βK * ‖b‖) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            exact norm_coeff_phi_mul_le hj hid a
        _ = _ := by ring
    · rw [pow_eq_zero_of_le (not_lt.1 hid) p.block.2.2.1]
      simpa using hR
  · rw [stepForm_zero_of_lt hm hβ (by omega) (by omega), norm_zero]
    exact hR

omit [FiniteDimensional ℂ K]

/-- The bounds for all pairs of slots: `1` for `(0,0)` and `(D-1,D-1)`, `λ_{jk}` for `j < D-1 < k` and for
`k < D-1 < j`, and `0` otherwise. -/
def slotBound (p : StepParams t e d) (j k : ℕ) : ℝ :=
  if (j = 0 ∧ k = 0) ∨ (j = p.D - 1 ∧ k = p.D - 1) then 1
  else if j < p.D - 1 ∧ p.D - 1 < k then tailBound p j k
  else if k < p.D - 1 ∧ p.D - 1 < j then tailBound p k j else 0

theorem slotBound_nonneg (j k : ℕ) : 0 ≤ slotBound p j k := by
  unfold slotBound
  split_ifs <;> first | exact zero_le_one | exact tailBound_nonneg _ _ | exact le_rfl

theorem slotBound_symm (j k : ℕ) : slotBound p j k = slotBound p k j := by
  unfold slotBound
  split_ifs <;> first | rfl | omega

theorem norm_stepForm_zero_bracket_le [FiniteDimensional ℂ K] (hm : p.D ≤ p.m) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ}
    (hβ : IsBalanced βK t) (j k : ℕ) (a b : K) :
    ‖p.stepForm βK 0 (bracket j a) (bracket k b)‖ ≤ slotBound p j k * formNorm βK * ‖a‖ * ‖b‖ := by
  unfold slotBound
  split_ifs with h1 h2 h3
  · rw [one_mul]
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [stepForm_zero_first hm hβ]; exact norm_apply_le_formNorm _ _ _
    · rw [stepForm_zero_last hm hβ]; exact norm_apply_le_formNorm _ _ _
  · exact norm_stepForm_zero_tail_le hm hβ h2.1 h2.2 a b
  · rw [stepForm_symm]
    exact (norm_stepForm_zero_tail_le hm hβ h3.1 h3.2 b a).trans_eq (by ring)
  · have h4 : p.stepForm βK 0 (bracket j a) (bracket k b) = 0 := by
      by_cases h5 : j + k < 2 * (p.D - 1)
      · exact stepForm_zero_of_lt hm hβ (by omega) h5 a b
      · by_cases h6 : p.D - 1 < k
        · exact stepForm_zero_tail_tail hm hβ (by omega) h6 a b
        · rw [stepForm_symm]; exact stepForm_zero_tail_tail hm hβ (by omega) (by omega) b a
    rw [h4]; simp

theorem ϱ_pow_le {n : ℕ} (hn : 1 ≤ n) : p.ϱ ^ n ≤ p.ϱ :=
  (pow_le_pow_of_le_one p.ϱ_pos.le p.ϱ_le hn).trans_eq (pow_one _)

theorem ϱ_le_div : p.ϱ ≤ p.ϱ / p.τ := le_div_self p.ϱ_pos.le p.τ_pos p.τ_le_one

/-- The entries for `j = 0`: `λ_{0k} ≤ ϱ` for `k = 2D-2`, `λ_{0k} ≤ 2ϱ/τ` for `k = 2D-1`, and `0` otherwise. -/
theorem tailBound_zero_le (k : ℕ) : tailBound p 0 k ≤
    (if k = 2 * (p.D - 1) then p.ϱ else 0) + if k = 2 * (p.D - 1) + 1 then 2 * (p.ϱ / p.τ) else 0 := by
  have hD := p.four_le_D
  have h0 := p.τ_pos
  have h1 := p.ϱ_pos
  have h2 : p.ϱ ^ (p.D - 1 - 0) ≤ p.ϱ := ϱ_pow_le (by omega)
  unfold tailBound coeffBound
  rw [ite_eq_left rfl, zero_add]
  split_ifs <;> first | omega | (simp; done) | simpa using h2 | skip
  rw [zero_add]
  calc _ ≤ p.ϱ * (2 / p.τ) := by gcongr
    _ = _ := by ring

/-- For `1 ≤ j < D-1` the sum over the slots `k` is at most `ϱ/(1-ϑ)`. -/
theorem sum_tailBound_row_le (hϱ : p.ϱ ≤ 1 - ‖t‖) {j : ℕ} (h1 : 1 ≤ j) (hj : j < p.D - 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, tailBound p j k ≤ p.ϱ / (1 - ‖t‖) := by
  obtain ⟨r, hr⟩ : ∃ r, j + r = p.D - 1 := ⟨p.D - 1 - j, by omega⟩
  calc ∑ k ∈ Finset.range n, tailBound p j k
      ≤ ∑ k ∈ Finset.Ico (p.D - 1 + r) (p.D - 1 + r + n), tailBound p j k := by
        refine sum_le_sum_of_eq_zero (fun _ => tailBound_nonneg _ _) fun k hk hk' => ?_
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Ico] at hk'
        rw [tailBound, ite_eq_right (by omega)]
    _ = p.ϱ ^ r * ∑ i ∈ Finset.range n, ((r + i - 1).choose i : ℝ) * ‖t‖ ^ i := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tailBound, ite_eq_left (by omega), coeffBound, ite_eq_right (by omega),
          show p.D - 1 - j = r by omega, show j + (p.D - 1 + r + i) - 2 * (p.D - 1) = i by omega]
    _ ≤ _ := pow_mul_sum_choose_mul_pow_le ‖t‖ p.ϱ (norm_nonneg t) p.norm_t_lt p.ϱ_pos hϱ r (by omega) n

/-- For a slot `k > D-1` the sum over the slots `1 ≤ j < D-1` is at most `ϱ`. -/
theorem sum_tailBound_col_le (hϱ : p.ϱ ≤ 1 - ‖t‖) {k : ℕ} (hk : p.D - 1 < k) :
    ∑ j ∈ Finset.Ico 1 (p.D - 1), tailBound p j k ≤ p.ϱ := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt hk
  set g : ℕ → ℝ := fun r => if r ≤ N + 1 then
    ((N + 1 - 1).choose (N + 1 - r) : ℝ) * p.ϱ ^ r * ‖t‖ ^ (N + 1 - r) else 0 with hg
  have hg0 (r : ℕ) : 0 ≤ g r := by
    have := p.ϱ_pos
    simp only [hg]; split_ifs <;> positivity
  calc ∑ j ∈ Finset.Ico 1 (p.D - 1), tailBound p j (p.D - 1 + N + 1)
      = ∑ j ∈ Finset.Ico 1 (p.D - 1), g (p.D - 1 - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        simp only [hg]
        rw [tailBound]
        refine if_ctx_congr (by omega) (fun h => ?_) fun _ => rfl
        rw [coeffBound, ite_eq_right (by omega),
          show j + (p.D - 1 + N + 1) - 2 * (p.D - 1) = N + 1 - (p.D - 1 - j) by omega,
          show p.D - 1 - j + (N + 1 - (p.D - 1 - j)) - 1 = N + 1 - 1 by omega]
        ring
    _ = ∑ r ∈ (Finset.Ico 1 (p.D - 1)).image (fun j => p.D - 1 - j), g r := by
        rw [Finset.sum_image fun a ha b hb hab => ?_]
        rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
        have : p.D - 1 - a = p.D - 1 - b := hab
        omega
    _ ≤ ∑ r ∈ Finset.Icc 1 (N + 1), g r := by
        refine sum_le_sum_of_eq_zero hg0 fun r hr hr' => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_Icc] at hr'
        exact ite_eq_right (by omega)
    _ = ∑ r ∈ Finset.Icc 1 (N + 1), ((N + 1 - 1).choose (N + 1 - r) : ℝ) * p.ϱ ^ r * ‖t‖ ^ (N + 1 - r) :=
        Finset.sum_congr rfl fun r hr => ite_eq_left (Finset.mem_Icc.1 hr).2
    _ ≤ p.ϱ := sum_choose_mul_pow_mul_pow_le ‖t‖ p.ϱ (norm_nonneg t) p.ϱ_pos hϱ (N + 1) (by omega)

/-- Every row sum of the bounds is at most `1 + 4ϱ/τ`. -/
theorem sum_slotBound_le (hϱ : p.ϱ ≤ 1 - ‖t‖) (j n : ℕ) :
    ∑ k ∈ Finset.range n, slotBound p j k ≤ 1 + 4 * p.ϱ / p.τ := by
  have hD := p.four_le_D
  have h0 := p.τ_pos
  have h1 : 0 < p.ϱ / p.τ := div_pos p.ϱ_pos h0
  have h2 := ϱ_le_div (p := p)
  rw [mul_div_assoc]
  rcases (by omega : j = 0 ∨ (1 ≤ j ∧ j < p.D - 1) ∨ j = p.D - 1 ∨ p.D - 1 < j) with rfl | h | rfl | h
  · -- the slot `0`
    calc ∑ k ∈ Finset.range n, slotBound p 0 k
        ≤ ∑ k ∈ Finset.range n, ((if k = 0 then 1 else 0) + ((if k = 2 * (p.D - 1) then p.ϱ else 0) +
            if k = 2 * (p.D - 1) + 1 then 2 * (p.ϱ / p.τ) else 0)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h3 := (tailBound_nonneg (p := p) 0 k).trans (tailBound_zero_le k)
          unfold slotBound
          split_ifs with h4 h5 h6 h7 h8 h9 <;> first | omega | skip
          all_goals (have := tailBound_zero_le (p := p) k; simp_all)
      _ ≤ 1 + (p.ϱ + 2 * (p.ϱ / p.τ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
            Finset.sum_ite_eq']
          have := p.ϱ_pos
          gcongr <;> split_ifs <;> first | exact le_rfl | positivity
      _ ≤ _ := by linarith
  · -- the slots `1, …, D-2`
    calc ∑ k ∈ Finset.range n, slotBound p j k ≤ ∑ k ∈ Finset.range n, tailBound p j k := by
          refine Finset.sum_le_sum fun k _ => ?_
          unfold slotBound
          split_ifs <;> first | omega | exact le_rfl | exact tailBound_nonneg _ _
      _ ≤ p.ϱ / (1 - ‖t‖) := sum_tailBound_row_le hϱ h.1 h.2 n
      _ ≤ p.ϱ / p.τ := div_le_div_of_nonneg_left p.ϱ_pos.le h0 p.τ_le
      _ ≤ _ := by linarith
  · -- the slot `D-1`
    calc ∑ k ∈ Finset.range n, slotBound p (p.D - 1) k
        ≤ ∑ k ∈ Finset.range n, if k = p.D - 1 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun k _ => ?_
          unfold slotBound
          split_ifs <;> first | omega | exact le_rfl
      _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
      _ ≤ _ := by linarith
  · -- the tail
    calc ∑ k ∈ Finset.range n, slotBound p j k ≤ ∑ k ∈ Finset.range (p.D - 1), slotBound p j k := by
          refine sum_le_sum_of_eq_zero (slotBound_nonneg j) fun k _ hk => ?_
          rw [Finset.mem_range] at hk
          unfold slotBound
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      _ = ∑ k ∈ Finset.range (p.D - 1), tailBound p k j := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          unfold slotBound
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hk, h⟩]
      _ = tailBound p 0 j + ∑ k ∈ Finset.Ico 1 (p.D - 1), tailBound p k j := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      _ ≤ 2 * (p.ϱ / p.τ) + p.ϱ := by
          refine add_le_add ((tailBound_zero_le j).trans ?_) (sum_tailBound_col_le hϱ h)
          split_ifs <;> first | omega | linarith
      _ ≤ _ := by linarith

theorem single_eq_bracket (j : Fin p.D') (a : K) :
    (PiLp.single 2 j a : p.Space) = bracket (j : ℕ) a := by
  ext k
  rw [← slot_coe k (bracket _ _), slot_bracket, PiLp.single_apply]
  exact if_congr (by simp [Fin.ext_iff]) rfl rfl

variable [FiniteDimensional ℂ K]

/-- **Theorem 4.9(c)**: `‖β^0‖ ≤ (1 + 4ϱ/τ)‖β_K‖`, for `ϱ ≤ 1 - ‖t‖`. -/
theorem formNorm_stepForm_zero_le (hm : p.D ≤ p.m) (hϱ : p.ϱ ≤ 1 - ‖t‖) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ}
    (hβ : IsBalanced βK t) : formNorm (p.stepForm βK 0) ≤ (1 + 4 * p.ϱ / p.τ) * formNorm βK := by
  have hF := formNorm_nonneg βK
  have hrow (j : Fin p.D') : ∑ k : Fin p.D', slotBound p j k * formNorm βK ≤
      (1 + 4 * p.ϱ / p.τ) * formNorm βK := by
    rw [← Finset.sum_mul, ← Finset.sum_range fun k => slotBound p j k]
    exact mul_le_mul_of_nonneg_right (sum_slotBound_le hϱ _ _) hF
  have h := formNorm_le_sqrt_of_blocks (β := p.stepForm βK 0)
    (m := fun j k : Fin p.D' => slotBound p j k * formNorm βK)
    (fun j k => mul_nonneg (slotBound_nonneg _ _) hF)
    (fun j k a b => by
      rw [single_eq_bracket, single_eq_bracket]
      exact norm_stepForm_zero_bracket_le hm hβ j k a b)
    hrow (fun k => by simpa only [slotBound_symm (p := p) _ (k : ℕ)] using hrow k)
  rwa [Real.sqrt_mul_self (by have := p.τ_pos; have := p.ϱ_pos; positivity)] at h

/-! ### Part (d) -/

/-- **Theorem 4.9(d)**: `β` is balanced for `S`. -/
theorem isBalanced_stepForm (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (ε : ℝ) : IsBalanced (p.stepForm βK ε) (p.S ε) :=
  p.isBalanced_normalForm_S ε _

omit [FiniteDimensional ℂ K] in
/-- `β = β^0 + εγ_Ω` -/
theorem stepForm_eq_add (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (ε : ℝ) :
    p.stepForm βK ε = p.stepForm βK 0 + (ε : ℂ) • p.stepGamma βK := by
  rw [stepForm, stepForm, Complex.ofReal_zero]
  exact normalForm_eq_add _ _ _

omit [FiniteDimensional ℂ K] in
/-- If `β_K = 0`, then `Ω = 0` and `γ_Ω = 0` (proof of Corollary 4.10). -/
theorem stepGamma_zero : p.stepGamma (0 : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) = 0 := by
  have h0 : p.Ωform (symbolOf (0 : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) t e) = fun _ _ => 0 := by
    funext i n; simp [Ωform, Ωone, Ωtwo, symbolOf]
  refine form_ext p.fBasis fun i j i' j' hi _ hi' _ => ?_
  simp only [stepGamma, h0, gammaForm, LinearMap.sub_apply, normalForm_apply p.fBasis _ _ hi hi', normalEntry, cutOff]
  simp

/-- **Theorem 4.9(d)**: `‖β - β^0‖ = ε‖γ_Ω‖`. -/
theorem formNorm_stepForm_sub (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) {ε : ℝ} (hε : 0 < ε) :
    formNorm (p.stepForm βK ε - p.stepForm βK 0) = ε * formNorm (p.stepGamma βK) := by
  have h0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have h1 : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε.le]
  rw [stepForm_eq_add, add_sub_cancel_left]
  refine le_antisymm ((formNorm_smul_le _ _).trans_eq (by rw [h1])) ?_
  have h2 := formNorm_smul_le (ε : ℂ)⁻¹ ((ε : ℂ) • p.stepGamma βK)
  rw [smul_smul, inv_mul_cancel₀ h0, one_smul, norm_inv, h1] at h2
  calc _ ≤ ε * (ε⁻¹ * formNorm ((ε : ℂ) • p.stepGamma βK)) := mul_le_mul_of_nonneg_left h2 hε.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]

/-- **Theorem 4.9(d)**: `‖β‖ ≤ (1 + 4ϱ/τ)‖β_K‖ + ε‖γ_Ω‖`, for `ϱ ≤ 1 - ‖t‖`. -/
theorem formNorm_stepForm_le (hm : p.D ≤ p.m) (hϱ : p.ϱ ≤ 1 - ‖t‖) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ}
    (hβ : IsBalanced βK t) {ε : ℝ} (hε : 0 < ε) :
    formNorm (p.stepForm βK ε) ≤ (1 + 4 * p.ϱ / p.τ) * formNorm βK + ε * formNorm (p.stepGamma βK) := by
  rw [← formNorm_stepForm_sub βK hε]
  have h := formNorm_add_le (p.stepForm βK 0) (p.stepForm βK ε - p.stepForm βK 0)
  rw [add_sub_cancel] at h
  linarith [formNorm_stepForm_zero_le hm hϱ hβ]

omit [FiniteDimensional ℂ K] in
/-- `‖Va‖ = ‖a‖`. That `V` is an isometry is part of Lemma 4.6. -/
private theorem norm_V_apply (a : K) : ‖p.V a‖ = ‖a‖ := by
  have hD := p.four_le_D
  have hD' := p.D_le_D'
  have h0 : ‖(bracket 0 a + bracket (p.D - 1) a : p.Space)‖ ^ 2 = 2 * ‖a‖ ^ 2 := by
    rw [norm_sq_eq_sum_slot, ← Finset.sum_subset_zero_on_sdiff (s₁ := {0, p.D - 1}) (f := fun _ => ‖a‖ ^ 2)]
    · rw [Finset.sum_pair (by omega)]; ring
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_range]; omega
    · intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [map_add, slot_bracket_ne hk.2.1, slot_bracket_ne hk.2.2]; simp
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · rw [map_add, slot_bracket_self p.D'_pos, slot_bracket_ne (by omega), add_zero]
      · rw [map_add, slot_bracket_self (by omega), slot_bracket_ne (by omega), zero_add]
  rw [V_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← sq_eq_sq₀ (by positivity) (norm_nonneg _), mul_pow, h0, inv_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- **Theorem 4.9(d)**: `|β(Va,Vb) - β_K(a,b)| ≤ ε‖γ_Ω‖‖a‖‖b‖`. -/
theorem norm_stepForm_V_sub_le (hm : p.D ≤ p.m) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced βK t) {ε : ℝ}
    (hε : 0 < ε) (a b : K) :
    ‖p.stepForm βK ε (p.V a) (p.V b) - βK a b‖ ≤ ε * formNorm (p.stepGamma βK) * ‖a‖ * ‖b‖ := by
  rw [← stepForm_zero_V hm hβ a b, ← formNorm_stepForm_sub βK hε, ← LinearMap.sub_apply, ← LinearMap.sub_apply]
  simpa only [norm_V_apply] using
    norm_apply_le_formNorm (p.stepForm βK ε - p.stepForm βK 0) (p.V a) (p.V b)

end Norm

end StepParams

end TwoSided
