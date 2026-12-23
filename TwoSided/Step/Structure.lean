/-
TwoSided/Step/Structure.lean — the structure of the step with a tail; the operators `Γ` and `S`.

Paper labels: `one:lem:structure` (Lemma 4.4), `one:eq:w` (4.3), `one:def:step` (Definition 4.3),
`one:eq:factors` (4.1), `one:eq:y` (4.2), `lem:joining` (Lemma 4.1), `one:prop:nrs` (Proposition 4.5),
`one:lem:slots` (Lemma 4.7), `one:lem:normalform` (Lemma 4.8), `subsec:step` (Section 4.1),
`subsec:step-form` (Section 4.2).

Paper (`two_sided.tex`), Section 4.1, after Definition 4.3: "For b ∈ K this means that (y-ω_jx)[b]_j = ϰ_j[b]_{j+1}
if j < D'-1, and that (y-ω_{D'-1}x)[b]_{D'-1} = 0. Since s_{j+1} = s_jϰ_j, it follows by induction on j that

  ∏_{k<j} (y-ω_kx) [b]_0 = s_j [b]_j (0 ≤ j < D'),   ∏_{k<D'} (y-ω_kx) [b]_0 = 0.                    (4.3)

Here the order of the factors does not matter: all entries of y are polynomials in t, so that x and y commute."

Lemma 4.4. "In the situation of Definition 4.3:
 (a) xy = yx, ‖y‖ ≤ ‖t‖+τ ≤ 1, and ‖y - x(P₊ - P₋)‖ ≤ 2τ.
 (b) y^{D'} = 0, and the vectors f_{ij} (0 ≤ i < d, 0 ≤ j < D') form a basis of K^{D'}; f_{ij} is supported in
     the slots 0,…,j, and its component in slot j is s_j t^i e.
 (c) S is nilpotent with the cyclic vector [e]_0, S^{i+dj}[e]_0 = ε^j f_{ij} for 0 ≤ i < d and 0 ≤ j < D',
     S^d = ε y, S^{dD'} = 0, ‖S - x‖ ≤ τ, and ‖S‖ ≤ 1.
 (d) For b ∈ K: yι₋b = -ι₋tb + ϰ_0[b]_1; yι₊b = ι₊tb if m = 0, and yι₊b = ι₊tb + ϰ_{D-1}[b]_D if m ≥ 1.
     Moreover ι₋*y^d = 0 and y^{d+m}ι₊ = 0.
 In particular, (K^{D'},S,[e]_0) is a block of dimension dD'."

Lean (all in the namespace `TwoSided.StepParams`).
* (4.3): `evalXY_slotPoly_bracket`, `evalXY_slotPoly_D'_bracket`. The product `∏_{k<j} (y-ω_kx)` is `F(x,y)` for the
  polynomial `F = slotPoly j = ∏_{k<j} (u-ω_kz) ∈ ℂ[z,u]`, which is `π_j` of Lemma 4.7.
* (a): `commute_xy`, `norm_y_le`, `norm_t_add_τ_le_one`, `norm_y_sub_le`. The proof gives the bound `τ` in the last one
  (`norm_y_sub_le_τ`), as the paper says.
* (b): `y_pow_D'`; `fBasis` with `fBasis_apply`; `slot_f_of_gt`, `slot_f_self`. `factor_identity` is the congruence
  (4.1) made homogeneous, in `ℂ[z,u]`.
* (d): `y_ιm`, `y_ιp_of_m_eq_zero`, `y_ιp_of_m_pos`, `ιm_adjoint_y_pow`, `y_pow_ιp`.
* `Γ` and `S ε = x + εΓ` (Definition 4.3), for every real `ε`; `Γ_apply_last`, `Γ_apply_of_lt`.
* (c): `S_pow_apply`, `S_pow_d`, `S_pow_dD'`, `norm_S_sub_x_le`, `norm_S_le`, `norm_S_le_one`.
* The last sentence: `isBlock_S`, `norm_bracket_e`.
* `evalXY` is `F ↦ F(x,y)` for `F ∈ ℂ[z,u]` (Section 4.2).
-/
import TwoSided.Step.Def
import TwoSided.Step.Joining
import Mathlib.Algebra.Polynomial.Homogenize

open Polynomial ContinuousLinearMap Module
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

namespace StepParams

open Step

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ}
  (p : StepParams t e d)

/-! ### Lemma 4.4(a) -/

/-- **Lemma 4.4(a)**: `xy = yx`. -/
theorem commute_xy : Commute p.x p.y := by
  refine ContinuousLinearMap.ext fun v => slots_ext fun j hj => ?_
  rw [clm_mul_apply, clm_mul_apply, slot_x]
  cases j with
  | zero => rw [slot_y_zero, slot_y_zero, slot_x, map_neg]
  | succ j =>
    rw [p.slot_y_succ hj, p.slot_y_succ hj]
    simp only [slot_x, map_add, map_smul]

theorem norm_shiftPart_le : ‖p.shiftPart‖ ≤ p.τ / 2 := by
  refine opNorm_le_of_slot (half_pos p.τ_pos).le ((Finset.range p.D').erase 0) (fun j => j - 1)
    ?_ ?_ ?_
  · intro a ha b hb hab
    simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
    have : a - 1 = b - 1 := hab
    omega
  · intro v j hj hs
    have : j = 0 := by simpa [hj] using hs
    rw [shiftPart, slot_ofSlots _ hj, this]; simp
  · intro v j hj
    simp only [Finset.mem_erase, Finset.mem_range] at hj
    rw [shiftPart, slot_ofSlots _ hj.2, ite_eq_right hj.1, smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (p.ϰ_pos _).le]
    exact mul_le_mul_of_nonneg_right (p.ϰ_le _) (norm_nonneg _)

theorem norm_diagPart_le : ‖p.diagPart‖ ≤ ‖t‖ := by
  refine opNorm_le_of_slot (norm_nonneg _) (Finset.range p.D') id
    (fun a _ b _ h => h) (fun v j hj hs => absurd (Finset.mem_range.2 hj) hs) ?_
  intro v j hj
  rw [diagPart, slot_ofSlots _ (Finset.mem_range.1 hj), smul_apply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (p.norm_mult_le_one j)).trans (t.le_opNorm _)

theorem norm_t_add_τ_le_one : ‖t‖ + p.τ ≤ 1 := by linarith [p.τ_le]

/-- **Lemma 4.4(a)**: `‖y‖ ≤ ‖t‖ + τ`. With `norm_t_add_τ_le_one` this gives `‖y‖ ≤ 1`. -/
theorem norm_y_le : ‖p.y‖ ≤ ‖t‖ + p.τ := by
  have h1 := norm_add_le p.shiftPart p.diagPart
  have := p.norm_shiftPart_le
  have := p.norm_diagPart_le
  have := p.τ_pos
  rw [y]; linarith

theorem norm_y_le_one : ‖p.y‖ ≤ 1 := p.norm_y_le.trans p.norm_t_add_τ_le_one

theorem norm_x_le : ‖p.x‖ ≤ ‖t‖ := norm_ampl_le t

theorem norm_x_le_one : ‖p.x‖ ≤ 1 := p.norm_x_le.trans p.norm_t_lt.le

/-- The diagonal part of `y` in the slots `1, …, D-2`. -/
theorem norm_diagPart_sub_le [CompleteSpace K] :
    ‖p.diagPart - p.x ∘L (p.Pp - p.Pm)‖ ≤ p.τ / 2 := by
  have h0 := half_pos p.τ_pos
  have hD := p.four_le_D
  refine opNorm_le_of_slot h0.le (Finset.range p.D') id
    (fun a _ b _ h => h) (fun v j hj hs => absurd (Finset.mem_range.2 hj) hs) ?_
  intro v j hj
  have hj' := Finset.mem_range.1 hj
  have key : slot j ((p.diagPart - p.x ∘L (p.Pp - p.Pm)) v) =
      (if j = 0 ∨ j = p.D - 1 then 0 else p.mult j) • t (slot j v) := by
    rw [sub_apply, comp_apply, sub_apply, map_sub, slot_x, map_sub, Pp_apply, Pm_apply, diagPart,
      slot_ofSlots _ hj', slot_bracket, slot_bracket, smul_apply, comp_apply]
    by_cases h1 : j = 0
    · have h2 : ¬(0 = p.D - 1) := by omega
      subst h1; simp [hj', h2]
    · by_cases h2 : j = p.D - 1
      · have h3 : p.mult j = 1 := by rw [h2, mult_last]
        have h4 : ¬(p.D - 1 = 0) := by omega
        subst h2; simp [hj', h3, h4]
      · simp [h1, h2]
  rw [key, norm_smul]
  refine mul_le_mul ?_ ((t.le_of_opNorm_le p.norm_t_lt.le _).trans_eq (one_mul _)) (norm_nonneg _) h0.le
  split_ifs with h
  · rw [norm_zero]; exact h0.le
  · rw [not_or] at h
    by_cases h2 : j + 1 < p.D
    · exact p.norm_mult_le (by omega) h2
    · rw [p.mult_tail (by omega), norm_zero]; exact h0.le

/-- The proof of Lemma 4.4(a) gives `‖y - x(P₊ - P₋)‖ ≤ τ`. -/
theorem norm_y_sub_le_τ [CompleteSpace K] : ‖p.y - p.x ∘L (p.Pp - p.Pm)‖ ≤ p.τ := by
  have h0 : p.y - p.x ∘L (p.Pp - p.Pm) =
      p.shiftPart + (p.diagPart - p.x ∘L (p.Pp - p.Pm)) := by rw [y]; abel
  have h1 := norm_add_le p.shiftPart (p.diagPart - p.x ∘L (p.Pp - p.Pm))
  have := p.norm_shiftPart_le
  have := p.norm_diagPart_sub_le
  rw [h0]; linarith

/-- **Lemma 4.4(a)**: `‖y - x(P₊ - P₋)‖ ≤ 2τ`. -/
theorem norm_y_sub_le [CompleteSpace K] : ‖p.y - p.x ∘L (p.Pp - p.Pm)‖ ≤ 2 * p.τ :=
  p.norm_y_sub_le_τ.trans (by linarith [p.τ_pos])

/-! ### `F(x,y)` -/

/-- **`F ↦ F(x,y)`** for `F ∈ ℂ[z,u] = ℂ[X][X]` (Section 4.2), where `z = C X` and `u = X`. -/
def evalXY : ℂ[X][X] →+* (p.Space →L[ℂ] p.Space) := evalPair p.x p.y p.commute_xy

@[simp] theorem evalXY_C (q : ℂ[X]) : p.evalXY (C q) = aeval p.x q := evalPair_C q

@[simp] theorem evalXY_X : p.evalXY X = p.y := evalPair_X

theorem evalXY_C_X : p.evalXY (C X) = p.x := evalPair_C_X

theorem evalXY_monomial (i j : ℕ) : p.evalXY (C (X ^ i) * X ^ j) = p.x ^ i * p.y ^ j :=
  evalPair_monomial i j

/-! ### (4.3) -/

/-- `y[b]_j = ω_j[tb]_j + ϰ_j[b]_{j+1}` for every slot `j`: (4.2), read by columns. For the last slot the second
term is `0`, since `[b]_{D'} = 0`. -/
theorem y_bracket (j : ℕ) (b : K) :
    p.y (bracket j b) = p.mult j • bracket j (t b) + (p.ϰ j : ℂ) • bracket (j + 1) b := by
  refine slots_ext fun k hk => ?_
  rw [map_add, map_smul, map_smul]
  cases k with
  | zero =>
    rw [slot_y_zero]
    rcases j.eq_zero_or_pos with rfl | hj
    · simp [slot_bracket, hk]
    · simp [slot_bracket, hj.ne]
  | succ k =>
    have hk' : k < p.D' := by omega
    rw [p.slot_y_succ hk]
    rcases eq_or_ne k j with rfl | h1
    · simp [slot_bracket, hk, hk']
    · rcases eq_or_ne (k + 1) j with rfl | h2
      · simp [slot_bracket, hk]
      · simp [slot_bracket, h1, h2]

/-- `(y - ω_jx)[b]_j = ϰ_j[b]_{j+1}` for every slot `j`; for the last slot, `[b]_{D'} = 0`. -/
theorem y_sub_x_bracket (j : ℕ) (b : K) :
    (p.y - p.mult j • p.x) (bracket j b) = (p.ϰ j : ℂ) • bracket (j + 1) b := by
  rw [sub_apply, smul_apply, y_bracket, x_bracket, add_sub_cancel_left]

/-- The polynomials `π_j = ∏_{k<j} (u - ω_k z) ∈ ℂ[z,u]` of Lemma 4.7, for every `j ≥ 0`. -/
def slotPoly (j : ℕ) : ℂ[X][X] := ∏ k ∈ Finset.range j, (X - C (C (p.mult k) * X))

@[simp] theorem slotPoly_zero : p.slotPoly 0 = 1 := by simp [slotPoly]

/-- `π_{j+1} = π_j (u - ω_j z)` -/
theorem slotPoly_succ (j : ℕ) : p.slotPoly (j + 1) = p.slotPoly j * (X - C (C (p.mult j) * X)) :=
  Finset.prod_range_succ _ _

/-- `u - az ↦ y - ax` -/
theorem evalXY_linear (a : ℂ) : p.evalXY (X - C (C a * X)) = p.y - a • p.x := by
  rw [map_sub, evalXY_X, evalXY_C, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

/-- **(4.3)**, first formula: `∏_{k<j} (y - ω_kx) [b]_0 = s_j [b]_j`, for every `j ≥ 0`. -/
theorem evalXY_slotPoly_bracket (j : ℕ) (b : K) :
    p.evalXY (p.slotPoly j) (bracket 0 b) = (p.s j : ℂ) • bracket j b := by
  induction j with
  | zero => rw [slotPoly_zero, map_one, clm_one_apply, s_zero]; simp
  | succ j ih =>
    rw [slotPoly_succ, mul_comm, map_mul, clm_mul_apply, ih, map_smul, evalXY_linear, y_sub_x_bracket,
      smul_smul, s_succ, Complex.ofReal_mul]

/-- **(4.3)**, second formula: `∏_{k<D'} (y - ω_kx) [b]_0 = 0`. -/
theorem evalXY_slotPoly_D'_bracket (b : K) : p.evalXY (p.slotPoly p.D') (bracket 0 b) = 0 := by
  rw [evalXY_slotPoly_bracket, bracket_of_le le_rfl, smul_zero]

/-! ### Lemma 4.4(b): `y^{D'} = 0` -/

/-- The congruence (4.1) made homogeneous: in `ℂ[z,u]`, `∏_{k<D} (u - ω_k z) ≡ u^D` modulo `z^d`. The left side is
`Σ_k c_k z^k u^{D-k}`, where `Σ_k c_k z^k` is the polynomial on the left of the congruence in (4.1). -/
theorem factor_identity : ∃ G : ℂ[X][X], p.slotPoly p.D = X ^ p.D + C (X ^ d) * G := by
  obtain ⟨r, hr⟩ := p.factors
  have hdD : d ≤ p.D := by have := p.D_ge; omega
  -- the factors of (4.1) and their homogenizations
  have hqdeg (k : ℕ) : (1 - C (p.mult k) * X : ℂ[X]).natDegree ≤ 1 := by compute_degree
  have hqh (k : ℕ) : (1 - C (p.mult k) * X : ℂ[X]).homogenize 1 =
      MvPolynomial.X 1 - MvPolynomial.C (p.mult k) * MvPolynomial.X 0 := by
    rw [homogenize_sub, homogenize_C_mul, homogenize_one, homogenize_X one_ne_zero]
    simp
  have h1 : (∏ k ∈ Finset.range p.D, (1 - C (p.mult k) * X : ℂ[X])).homogenize p.D =
      ∏ k ∈ Finset.range p.D, (MvPolynomial.X 1 - MvPolynomial.C (p.mult k) * MvPolynomial.X 0) := by
    have h := homogenize_finsetProd (s := Finset.range p.D)
      (p := fun k => (1 - C (p.mult k) * X : ℂ[X])) (n := fun _ => 1) fun k _ => hqdeg k
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h
    rw [h]
    exact Finset.prod_congr rfl fun k _ => hqh k
  -- the other side
  have hc : ∏ k ∈ Finset.range p.D, (1 - C (p.mult k) * X : ℂ[X]) = 1 + X ^ d * r := by
    rw [prod_mult, ← hr]; ring
  have hrdeg : r.natDegree ≤ p.D - d := by
    by_cases hr0 : r = 0
    · simp [hr0]
    have h3 : (X ^ d * r).natDegree ≤ p.D := by
      rw [show X ^ d * r = ∏ k ∈ Finset.range p.D, (1 - C (p.mult k) * X : ℂ[X]) - 1 by rw [hc]; ring]
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun k _ => hqdeg k).trans ?_)
      simp
    rw [natDegree_X_pow_mul _ hr0] at h3
    omega
  have h2 : (1 + X ^ d * r : ℂ[X]).homogenize p.D =
      MvPolynomial.X 1 ^ p.D + MvPolynomial.X 0 ^ d * r.homogenize (p.D - d) := by
    rw [homogenize_add, homogenize_one]
    conv_lhs => rw [show p.D = d + (p.D - d) by omega]
    rw [homogenize_mul _ _ (by simp) hrdeg, homogenize_X_pow le_rfl, show d + (p.D - d) = p.D by omega]
    simp
  -- substitute
  have h3 := congrArg (MvPolynomial.aeval (R := ℂ) ![(C X : ℂ[X][X]), X]) (h1.symm.trans (hc ▸ h2))
  refine ⟨MvPolynomial.aeval (R := ℂ) ![(C X : ℂ[X][X]), X] (r.homogenize (p.D - d)), ?_⟩
  simp only [map_mul, map_add, map_sub, map_pow, map_prod, MvPolynomial.aeval_X,
    MvPolynomial.algHom_C, Matrix.cons_val_zero, Matrix.cons_val_one] at h3
  rw [map_pow, ← h3, slotPoly]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h5 (a : ℂ) : algebraMap ℂ ℂ[X][X] a = C (C a) := rfl
  rw [h5, C_mul]

/-- The product of the operators `y - ω_kx`, `0 ≤ k < D'`, is `y^{D'}`. -/
theorem evalXY_slotPoly_D' : p.evalXY (p.slotPoly p.D') = p.y ^ p.D' := by
  obtain ⟨G, hG⟩ := p.factor_identity
  have h1 : ∏ k ∈ Finset.range p.m, (X - C (C (p.mult (p.D + k)) * X) : ℂ[X][X]) = X ^ p.m := by
    rw [Finset.prod_eq_pow_card (b := X) fun k _ => by rw [p.mult_tail (Nat.le_add_right _ k)]; simp,
      Finset.card_range]
  have h2 : p.slotPoly p.D' = (X ^ p.D + C (X ^ d) * G) * X ^ p.m := by
    rw [← hG, ← h1, slotPoly, D'_eq, Finset.prod_range_add]; rfl
  have h3 : p.evalXY (C (X ^ d)) = 0 := by rw [evalXY_C, map_pow, aeval_X, x_pow_d]
  rw [h2, map_mul, map_add, map_mul, h3, zero_mul, add_zero, map_pow, map_pow, evalXY_X, ← pow_add]
  rfl

/-- **Lemma 4.4(b)**: `y^{D'} = 0`. By (4.3) it is `0` on the slot `0`; and it commutes with `x` and `y`. -/
theorem y_pow_D' : p.y ^ p.D' = 0 := by
  have h0 (b : K) : (p.y ^ p.D') (bracket 0 b) = 0 := by
    rw [← evalXY_slotPoly_D', evalXY_slotPoly_D'_bracket]
  have h1 (j : ℕ) (b : K) : (p.y ^ p.D') (bracket j b) = 0 := by
    have h2 : (p.s j : ℂ) • (p.y ^ p.D') (bracket j b) = 0 := by
      rw [← map_smul, ← evalXY_slotPoly_bracket, ← evalXY_slotPoly_D', ← clm_mul_apply, ← map_mul, mul_comm,
        map_mul, clm_mul_apply, evalXY_slotPoly_D', h0, map_zero]
    exact (smul_eq_zero.1 h2).resolve_left (by exact_mod_cast (p.s_pos j).ne')
  refine ContinuousLinearMap.ext fun v => ?_
  conv_lhs => rw [← sum_bracket_slot v]
  rw [map_sum, zero_apply]
  exact Finset.sum_eq_zero fun j _ => h1 j _

/-! ### Lemma 4.4(b): the basis `f_{ij}` -/

theorem slot_y_pow_e (j : ℕ) : (∀ k, j < k → slot k ((p.y ^ j) (bracket 0 e : p.Space)) = 0) ∧
    (j < p.D' → slot j ((p.y ^ j) (bracket 0 e : p.Space)) = (p.s j : ℂ) • e) := by
  induction j with
  | zero =>
    refine ⟨fun k hk => ?_, fun hj => ?_⟩
    · rw [pow_zero, clm_one_apply, slot_bracket_ne hk.ne']
    · rw [pow_zero, clm_one_apply, slot_bracket_self hj]; simp
  | succ j ih =>
    refine ⟨fun k hk => ?_, fun hj => ?_⟩
    · by_cases hD : k < p.D'
      · obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ', clm_mul_apply, p.slot_y_succ hD, ih.1 k (by omega), ih.1 (k + 1) (by omega)]
        simp
      · exact slot_of_le (not_lt.1 hD) _
    · rw [pow_succ', clm_mul_apply, p.slot_y_succ hj, ih.2 (by omega), ih.1 (j + 1) (by omega),
        s_succ, smul_smul]
      simp [mul_comm]

/-- **Lemma 4.4(b)**: `f_{ij}` is supported in the slots `0, …, j`. -/
theorem slot_f_of_gt (i : ℕ) {j k : ℕ} (h : j < k) : slot k (p.f i j) = 0 := by
  rw [f, slot_x_pow, (p.slot_y_pow_e j).1 k h, map_zero]

/-- **Lemma 4.4(b)**: the component of `f_{ij}` in slot `j` is `s_j t^i e`. -/
theorem slot_f_self (i : ℕ) {j : ℕ} (h : j < p.D') : slot j (p.f i j) = (p.s j : ℂ) • (t ^ i) e := by
  rw [f, slot_x_pow, (p.slot_y_pow_e j).2 h, map_smul]

/-- `x f_{ij} = f_{i+1,j}` -/
theorem x_f (i j : ℕ) : p.x (p.f i j) = p.f (i + 1) j := by
  rw [f, f, pow_succ', clm_mul_apply]

/-- `y f_{ij} = f_{i,j+1}` -/
theorem y_f (i j : ℕ) : p.y (p.f i j) = p.f i (j + 1) := by
  rw [f, f, ← clm_mul_apply, ← (p.commute_xy.pow_left i).eq, clm_mul_apply, ← clm_mul_apply p.y,
    ← pow_succ']

theorem f_zero_zero : p.f 0 0 = bracket 0 e := by simp [f]

/-- `f_{ij} = 0` for `i ≥ d` -/
theorem f_of_le_left {i : ℕ} (hi : d ≤ i) (j : ℕ) : p.f i j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [f, pow_add, x_pow_d, zero_mul, zero_apply]

/-- `f_{ij} = 0` for `j ≥ D'` -/
theorem f_of_le_right (i : ℕ) {j : ℕ} (hj : p.D' ≤ j) : p.f i j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [f, pow_add, y_pow_D', zero_mul, zero_apply, map_zero]

theorem finrank_space : finrank ℂ p.Space = d * p.D' := by
  rw [(WithLp.linearEquiv 2 ℂ (Fin p.D' → K)).finrank_eq]
  have := p.block.finiteDimensional
  rw [finrank_pi_fintype]
  simp [p.block.2.1, mul_comm]

theorem span_f : Submodule.span ℂ (Set.range fun ij : Fin d × Fin p.D' => p.f ij.1 ij.2) = ⊤ := by
  set F := Submodule.span ℂ (Set.range fun ij : Fin d × Fin p.D' => p.f ij.1 ij.2) with hF
  have key (n : ℕ) (hn : n ≤ p.D') (v : p.Space) (hv : ∀ k, n ≤ k → slot k v = 0) : v ∈ F := by
    induction n generalizing v with
    | zero =>
      rw [slots_ext (v := v) (w := 0) fun k _ => by rw [hv k (Nat.zero_le k), map_zero]]
      exact F.zero_mem
    | succ n ih =>
      have hs : (p.s n : ℂ) ≠ 0 := by exact_mod_cast (p.s_pos n).ne'
      set w : p.Space := ∑ i : Fin d, (p.block.powBasis.repr (slot n v) i * (p.s n : ℂ)⁻¹) • p.f i n
        with hw
      have hwF : w ∈ F := F.sum_mem fun i _ =>
        F.smul_mem _ (Submodule.subset_span ⟨(i, ⟨n, hn⟩), rfl⟩)
      have h1 : v - w ∈ F := by
        refine ih (by omega) _ fun k hk => ?_
        rcases hk.eq_or_lt with rfl | hk
        · have h2 := p.block.powBasis.sum_repr (slot n v)
          simp only [IsBlock.powBasis_apply] at h2
          rw [map_sub, hw, map_sum, sub_eq_zero]
          conv_lhs => rw [← h2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, p.slot_f_self _ hn, smul_smul, inv_mul_cancel_right₀ hs]
        · rw [map_sub, hv k hk, hw, map_sum, zero_sub, neg_eq_zero]
          exact Finset.sum_eq_zero fun i _ => by rw [map_smul, p.slot_f_of_gt _ hk, smul_zero]
      simpa using F.add_mem h1 hwF
  exact eq_top_iff.2 fun v _ => key p.D' le_rfl v fun k hk => slot_of_le hk v

theorem linearIndependent_f :
    LinearIndependent ℂ fun ij : Fin d × Fin p.D' => p.f ij.1 ij.2 :=
  linearIndependent_of_top_le_span_of_card_eq_finrank p.span_f.ge (by simp [finrank_space])

/-- **Lemma 4.4(b)**: the vectors `f_{ij}`, `i < d`, `j < D'`, form a basis of `K^{D'}`. -/
def fBasis : Basis (Fin d × Fin p.D') ℂ p.Space := Basis.mk p.linearIndependent_f p.span_f.ge

@[simp] theorem fBasis_apply (ij : Fin d × Fin p.D') : p.fBasis ij = p.f ij.1 ij.2 :=
  Basis.mk_apply _ _ _

/-- The convention `f_{d,j} = f_{i,D'} = 0` of Lemma 4.1 holds for the vectors `f_{ij} = x^i y^j [e]_0`. -/
theorem extBasis_fBasis (i j : ℕ) : extBasis p.fBasis i j = p.f i j := by
  by_cases hi : i < d
  · by_cases hj : j < p.D'
    · rw [extBasis, dite_eq_left ⟨hi, hj⟩, fBasis_apply]
    · rw [extBasis_of_le_right _ _ (not_lt.1 hj), p.f_of_le_right _ (not_lt.1 hj)]
  · rw [extBasis_of_le_left _ (not_lt.1 hi), p.f_of_le_left (not_lt.1 hi)]

/-- The operators `x` and `y` satisfy the hypothesis of Lemma 4.1 for the basis `(f_{ij})`. -/
theorem isChainPair : IsChainPair p.fBasis (p.x : p.Space →ₗ[ℂ] p.Space) (p.y : p.Space →ₗ[ℂ] p.Space) where
  x_apply i j _ _ := by rw [extBasis_fBasis, extBasis_fBasis]; exact p.x_f i j
  y_apply i j _ _ := by rw [extBasis_fBasis, extBasis_fBasis]; exact p.y_f i j

/-! ### Lemma 4.4(d) -/

/-- **Lemma 4.4(d)**: `yι₋b = -ι₋tb + ϰ_0[b]_1`. -/
theorem y_ιm (b : K) : p.y (p.ιm b) = -p.ιm (t b) + (p.ϰ 0 : ℂ) • bracket 1 b := by
  rw [ιm_apply, ιm_apply, y_bracket, mult_zero, neg_one_smul]

/-- **Lemma 4.4(d)**: `yι₊b = ι₊tb + ϰ_{D-1}[b]_D`; for `m = 0` there is no slot `D`, and `[b]_D = 0`. -/
theorem y_ιp (b : K) : p.y (p.ιp b) = p.ιp (t b) + (p.ϰ (p.D - 1) : ℂ) • bracket p.D b := by
  have := p.four_le_D
  rw [ιp_apply, ιp_apply, y_bracket, mult_last, one_smul, show p.D - 1 + 1 = p.D by omega]

/-- **Lemma 4.4(d)**: `yι₊b = ι₊tb` if `m = 0`. -/
theorem y_ιp_of_m_eq_zero (hm : p.m = 0) (b : K) : p.y (p.ιp b) = p.ιp (t b) := by
  rw [y_ιp, bracket_of_le (by rw [D'_eq, hm, add_zero]), smul_zero, add_zero]

/-- **Lemma 4.4(d)**: `yι₊b = ι₊tb + ϰ_{D-1}[b]_D` if `m ≥ 1`, where `D` is a slot. -/
theorem y_ιp_of_m_pos (hm : 1 ≤ p.m) (b : K) :
    p.y (p.ιp b) = p.ιp (t b) + (p.ϰ (p.D - 1) : ℂ) • incl ⟨p.D, by unfold D'; omega⟩ b := p.y_ιp b

theorem slot_zero_y_pow (k : ℕ) (v : p.Space) : slot 0 ((p.y ^ k) v) = (-1 : ℂ) ^ k • (t ^ k) (slot 0 v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', clm_mul_apply, slot_y_zero, ih, map_smul, pow_succ', pow_succ', clm_mul_apply]
    simp

/-- **Lemma 4.4(d)**: `ι₋*y^d = 0`. -/
theorem ιm_adjoint_y_pow [CompleteSpace K] : adjoint p.ιm.toContinuousLinearMap ∘L p.y ^ d = 0 := by
  ext v
  rw [adjoint_ιm, comp_apply, slot_zero_y_pow, p.block.2.2.1]; simp

/-- In the tail `y` moves every slot to the next one: `s_j y^n[b]_j = s_{j+n}[b]_{j+n}` for `j ≥ D`. -/
theorem y_pow_bracket_tail {j : ℕ} (hj : p.D ≤ j) (n : ℕ) (b : K) :
    (p.s j : ℂ) • (p.y ^ n) (bracket j b) = (p.s (j + n) : ℂ) • bracket (j + n) b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply, ← map_smul, ih, map_smul, y_bracket, p.mult_tail (by omega), zero_smul,
      zero_add, smul_smul, ← Nat.add_assoc, s_succ, Complex.ofReal_mul]

/-- `y^m[b]_D = 0`: the slot `D` is the first one of the tail, which has `m` slots. -/
theorem y_pow_m_bracket_D (b : K) : (p.y ^ p.m) (bracket p.D b) = 0 := by
  have h := p.y_pow_bracket_tail le_rfl p.m b
  rw [← D'_eq, bracket_of_le le_rfl, smul_zero] at h
  exact (smul_eq_zero.1 h).resolve_left (by exact_mod_cast (p.s_pos p.D).ne')

/-- **Lemma 4.4(d)**: `y^{d+m}ι₊ = 0`. By the second formula of (d), `y^m yι₊ = y^m ι₊t`, so that
`y^m y^k ι₊ = y^m ι₊t^k` for every `k`; and `t^d = 0`. -/
theorem y_pow_ιp : (p.y ^ (d + p.m)) ∘L p.ιp.toContinuousLinearMap = 0 := by
  have h1 (b : K) : p.y ((p.y ^ p.m) (p.ιp b)) = (p.y ^ p.m) (p.ιp (t b)) := by
    rw [← clm_mul_apply, ← pow_succ', pow_succ, clm_mul_apply, y_ιp, map_add, map_smul, y_pow_m_bracket_D,
      smul_zero, add_zero]
  have h2 (k : ℕ) (b : K) : (p.y ^ k) ((p.y ^ p.m) (p.ιp b)) = (p.y ^ p.m) (p.ιp ((t ^ k) b)) := by
    induction k generalizing b with
    | zero => simp
    | succ k ih => rw [pow_succ, clm_mul_apply, h1, ih, pow_succ, clm_mul_apply]
  ext1 b
  rw [comp_apply, pow_add, clm_mul_apply]
  refine (h2 d b).trans ?_
  rw [p.block.2.2.1]; simp

/-! ### Definition 4.3, end: `Γ` and `S`; Lemma 4.4(c) -/

section Gamma

variable [FiniteDimensional ℂ K]

/-- **The operator `Γ`** of Definition 4.3: `Γf_{d-1,j} = f_{0,j+1}` and `Γf_{ij} = 0` for `i < d-1`. -/
def Γ : p.Space →L[ℂ] p.Space := LinearMap.toContinuousLinearMap (joinMap p.fBasis)

/-- **The operator `S = x + εΓ`** of Definition 4.3, for every real `ε`. For the step, `ε > 0` and
`ε‖Γ‖ ≤ τ`; these are hypotheses of the theorems that need them. -/
def S (ε : ℝ) : p.Space →L[ℂ] p.Space := p.x + (ε : ℂ) • p.Γ

/-- `Γf_{d-1,j} = f_{0,j+1}`, for every `j ≥ 0` -/
theorem Γ_apply_last {i : ℕ} (hi : i + 1 = d) (j : ℕ) : p.Γ (p.f i j) = p.f 0 (j + 1) := by
  rw [← extBasis_fBasis, ← extBasis_fBasis]; exact joinMap_last p.fBasis hi j

/-- `Γf_{ij} = 0` for `i < d-1` and every `j ≥ 0` -/
theorem Γ_apply_of_lt {i : ℕ} (hi : i + 1 < d) (j : ℕ) : p.Γ (p.f i j) = 0 := by
  rw [← extBasis_fBasis]; exact joinMap_of_lt p.fBasis hi j

/-- There are numbers `ε` as in Definition 4.3, below every given bound. -/
theorem exists_ε {δ : ℝ} (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ε * ‖p.Γ‖ ≤ p.τ := by
  have h0 := p.τ_pos
  have h1 : 0 < ‖p.Γ‖ + 1 := by positivity
  refine ⟨min δ (p.τ / (‖p.Γ‖ + 1)), lt_min hδ (by positivity), min_le_left _ _, ?_⟩
  calc _ ≤ p.τ / (‖p.Γ‖ + 1) * (‖p.Γ‖ + 1) :=
        mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
    _ = p.τ := div_mul_cancel₀ _ h1.ne'

theorem coe_S (ε : ℝ) : (p.S ε : p.Space →ₗ[ℂ] p.Space) = (p.x : p.Space →ₗ[ℂ] p.Space) +
    (ε : ℂ) • joinMap p.fBasis := rfl

theorem S_pow_eq (ε : ℝ) (k : ℕ) (v : p.Space) : (p.S ε ^ k) v =
    (((p.x : p.Space →ₗ[ℂ] p.Space) + (ε : ℂ) • joinMap p.fBasis) ^ k) v := by
  rw [← coe_S]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', clm_mul_apply, ih, pow_succ', Module.End.mul_apply]; rfl

/-- **Lemma 4.4(c)**: `S^{i+dj}[e]_0 = ε^j f_{ij}` for `i < d` and every `j ≥ 0`. -/
theorem S_pow_apply (ε : ℝ) {i : ℕ} (hi : i < d) (j : ℕ) :
    (p.S ε ^ (i + d * j)) (bracket 0 e) = (ε : ℂ) ^ j • p.f i j := by
  rw [S_pow_eq, ← extBasis_fBasis, ← p.isChainPair.joining_pow_apply (ε : ℂ) hi j, extBasis_fBasis,
    f_zero_zero]

variable {ε : ℝ}

/-- **Lemma 4.4(c)**: `S^d = εy`. -/
theorem S_pow_d (hε : 0 < ε) : p.S ε ^ d = (ε : ℂ) • p.y := by
  ext1 v
  rw [S_pow_eq, p.isChainPair.joining_pow (Complex.ofReal_ne_zero.2 hε.ne')]; rfl

/-- **Lemma 4.4(c)**: `S^{dD'} = 0`; in particular `S` is nilpotent. -/
theorem S_pow_dD' (hε : 0 < ε) : p.S ε ^ (d * p.D') = 0 := by
  ext1 v
  rw [S_pow_eq, p.isChainPair.joining_pow_mul (Complex.ofReal_ne_zero.2 hε.ne')]; rfl

/-- **Lemma 4.4(c)**: `‖S - x‖ ≤ τ`. -/
theorem norm_S_sub_x_le (hε : 0 < ε) (hΓ : ε * ‖p.Γ‖ ≤ p.τ) : ‖p.S ε - p.x‖ ≤ p.τ := by
  rwa [S, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]

/-- `‖S‖ ≤ ‖t‖ + τ` (proof of Lemma 4.4(c)) -/
theorem norm_S_le (hε : 0 < ε) (hΓ : ε * ‖p.Γ‖ ≤ p.τ) : ‖p.S ε‖ ≤ ‖t‖ + p.τ := by
  have h1 := norm_add_le p.x (p.S ε - p.x)
  rw [add_sub_cancel] at h1
  linarith [p.norm_x_le, p.norm_S_sub_x_le hε hΓ]

/-- **Lemma 4.4(c)**: `‖S‖ ≤ 1`. -/
theorem norm_S_le_one (hε : 0 < ε) (hΓ : ε * ‖p.Γ‖ ≤ p.τ) : ‖p.S ε‖ ≤ 1 :=
  (p.norm_S_le hε hΓ).trans p.norm_t_add_τ_le_one

/-- **Lemma 4.4, last sentence**: `(K^{D'}, S, [e]_0)` is a block of dimension `dD'`. This contains that `[e]_0`
is cyclic for `S` (Lemma 4.4(c)). -/
theorem isBlock_S (hε : 0 < ε) : IsBlock (p.S ε) (bracket 0 e) (d * p.D') := by
  refine ⟨Nat.mul_pos p.d_pos p.D'_pos, p.finrank_space, p.S_pow_dD' hε, ?_⟩
  have h := p.isChainPair.joining_span (Complex.ofReal_ne_zero.2 hε.ne')
  simpa only [extBasis_fBasis, f_zero_zero, ← S_pow_eq] using h

end Gamma

/-- `‖[e]_0‖ = 1`: the block `(K^{D'}, S, [e]_0)` has a cyclic vector of norm `1`. -/
theorem norm_bracket_e : ‖(bracket 0 e : p.Space)‖ = 1 := by
  rw [norm_bracket p.D'_pos, p.e_norm]

end StepParams

end TwoSided
