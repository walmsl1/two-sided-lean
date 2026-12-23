/-
TwoSided/Construction/Forms.lean — the forms `β_n` on the tower of Section 6.1.

Paper labels: `subsec:mainproof` (Section 6.2), `subsec:construction` (Section 6.1), `lem:limitform` (Lemma 2.4),
`eq:almostcompat` (2.3), `one:cor:P` (Corollary 4.10), `one:prop:convform` (Proposition 5.9).

  Section 6.2. "The form. The norms of the forms β_n are bounded: by induction on n,
     ‖β_n‖ ≤ 1 + 2 Σ_{j=1}^n δ_j ≤ 5/4.
  Indeed, ‖β_0‖ = 1 and Σ_{j≥1} δ_j = 1/8; at an even level ‖β_{n+1}‖ ≤ (1+δ_{n+1})‖β_n‖ ≤ ‖β_n‖ + 2δ_{n+1} by
  Corollary 4.10; and at an odd level ‖β_{n+1}‖ ≤ ‖β_n‖ + δ_{n+1} by Proposition 5.9. The forms are also
  compatible in the sense of (2.3):
     |β_{n+1}(V_na,V_nb) − β_n(a,b)| ≤ ε_n‖a‖‖b‖   (a,b ∈ K_n).
  At the even levels this holds with ε_n = δ_{n+1}‖β_n‖ ≤ 2δ_{n+1}, by Corollary 4.10; at the odd levels it holds
  with ε_n = δ_{n+1} + ½τ_{n+1}(‖β_n‖ + δ_{n+1}) ≤ δ_{n+1} + ¾τ_{n+1}, by Proposition 5.9 with the tolerances chosen in
  Section 6.1. Since τ_{n+1} ≤ 2^{−n−1},
     Σ_{n≥0} ε_n ≤ 2 Σ_{n≥0} 2^{−n−4} + ¾ Σ_{n odd} 2^{−n−1} = ¼ + ¼ < 1 = |β_0(e_0,e_0)|."

Lean: `Params.forms` are the forms, `Params.formNorm_forms_le` is the bound of the norms; `formErr n` is the bound
`2^{−n−3}`, plus `¾2^{−n−1}` for odd `n`, of `ε_n`; its sum is `1/2`.
-/
import TwoSided.Construction.Tower

open Polynomial Filter Topology

noncomputable section

namespace TwoSided

open InvSubset

/-! ### The errors -/

/-- The bound `2δ_{n+1} + [n odd] ¾2^{−n−1}` of `ε_n`. -/
def formErr (n : ℕ) : ℝ := 2 * delta n + if Even n then 0 else 3 / 4 * (1 / 2 : ℝ) ^ (n + 1)

/-- `2 Σ_n 2^{−n−4} + ¾ Σ_{n odd} 2^{−n−1} = ¼ + ¼`. -/
theorem hasSum_formErr : HasSum formErr (1 / 2) := by
  have h1 : HasSum (fun n => 2 * delta n) (1 / 4) := by
    have h := (hasSum_geometric_two.mul_left ((1 / 2 : ℝ) ^ 4)).mul_left 2
    convert h using 1
    · ext n; rw [delta, pow_add]; ring
    · norm_num
  have h2 : HasSum (fun n : ℕ => if Even n then 0 else 3 / 4 * (1 / 2 : ℝ) ^ (n + 1)) (1 / 4) := by
    have he : HasSum (fun k : ℕ => if Even (2 * k) then 0 else 3 / 4 * (1 / 2 : ℝ) ^ (2 * k + 1)) 0 := by
      simp only [even_two_mul, ite_true]
      exact hasSum_zero
    have ho : HasSum (fun k : ℕ => if Even (2 * k + 1) then 0
        else 3 / 4 * (1 / 2 : ℝ) ^ (2 * k + 1 + 1)) (1 / 4) := by
      have h := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).mul_left (3 / 16)
      convert h using 1
      · ext k
        rw [ite_eq_right (by simp), pow_add, pow_add, pow_mul]
        norm_num
        ring
      · norm_num
    have h := HasSum.even_add_odd
      (f := fun n : ℕ => if Even n then 0 else 3 / 4 * (1 / 2 : ℝ) ^ (n + 1)) he ho
    rwa [zero_add] at h
  convert h1.add h2 using 1
  · rfl
  · norm_num

/-! ### The forms -/

namespace Params

variable (P : Params)

/-- The forms `β_n` on the tower. -/
def forms (n : ℕ) : P.tower.K n →ₗ[ℂ] P.tower.K n →ₗ[ℂ] ℂ := (P.lev n).A.β

theorem forms_balanced (n : ℕ) : IsBalanced (P.forms n) (P.tower.t n) := (P.lev n).A.bal

/-- `β_0(e_0, e_0) = 1`. -/
theorem forms_zero : P.forms 0 (P.tower.e 0) (P.tower.e 0) = 1 := mul_one (1 : ℂ)

/-- `‖β_n‖ ≤ 1 + 2 Σ_{j=1}^n δ_j = 1 + ¼(1 − 2^{−n})`. -/
theorem formNorm_forms_le_aux (n : ℕ) :
    formNorm (P.lev n).A.β ≤ 1 + 1 / 4 * (1 - (1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, sub_self, mul_zero, add_zero]
    exact formNorm_le_of_bound (E := ℂ) (LinearMap.mul ℂ ℂ) zero_le_one fun x y => by
      rw [LinearMap.mul_apply', norm_mul, one_mul]
  | succ n ih =>
    have hδ : delta n = (1 / 2 : ℝ) ^ n / 16 := by rw [delta, pow_add]; norm_num; ring
    have hp : 0 < (1 / 2 : ℝ) ^ n := by positivity
    have h1 : formNorm (P.lev (n + 1)).A.β ≤ formNorm (P.lev n).A.β + 2 * delta n := by
      by_cases hn : Even n
      · have h := (P.stp n).form_norm_sep hn
        nlinarith [delta_pos n]
      · have h := (P.stp n).form_norm_conv hn
        linarith [delta_pos n]
    rw [pow_succ]
    linarith

/-- **`‖β_n‖ ≤ 5/4`**. -/
theorem formNorm_forms_le (n : ℕ) : formNorm (P.forms n) ≤ 5 / 4 := by
  have h : formNorm (P.forms n) ≤ _ := P.formNorm_forms_le_aux n
  have hp : 0 < (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- **(2.3)** for the forms `β_n`: `|β_{n+1}(V_na,V_nb) − β_n(a,b)| ≤ ε_n‖a‖‖b‖`. -/
theorem forms_compat (n : ℕ) (a b : P.tower.K n) :
    ‖P.forms (n + 1) (P.tower.V n a) (P.tower.V n b) - P.forms n a b‖ ≤ formErr n * ‖a‖ * ‖b‖ := by
  have h0 : formNorm (P.lev n).A.β ≤ 5 / 4 := P.formNorm_forms_le n
  have hδ := delta_pos n
  have hδ1 : delta n ≤ 1 / 16 := by
    have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [delta, pow_add]; norm_num; linarith
  have hab : ∀ {x : ℝ}, x ≤ formErr n → x * ‖a‖ * ‖b‖ ≤ formErr n * ‖a‖ * ‖b‖ := fun h =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg a)) (norm_nonneg b)
  by_cases hn : Even n
  · refine ((P.stp n).form_compat_sep hn a b).trans (hab ?_)
    rw [formErr, ite_eq_left hn]
    nlinarith
  · refine ((P.stp n).form_compat_conv hn a b).trans (hab ?_)
    rw [formErr, ite_eq_right hn]
    have hτ := P.tauNext_pos n
    have hτ1 := P.tauNext_le n
    nlinarith

end Params

end TwoSided
