/-
TwoSided/Step/Def.lean — the step with a tail: its parameters, the operators `x`, `y`, the vectors `f_{ij}`.

Paper labels: `one:def:step` (Definition 4.3), `one:eq:factors` (4.1), `one:eq:y` (4.2),
`one:lem:structure` (Lemma 4.4), `lem:factors` (Lemma 4.2), `subsec:step` (Section 4.1),
`subsec:step-form` (Section 4.2), `lem:seplevel` (Lemma 4.6).

Paper (`two_sided.tex`), Section 4.1: "(K,t,e) is a block of dimension d with ‖t‖ < 1. For an integer D' ≥ 2
let K^{D'} be the orthogonal sum of D' copies of K, the slots 0,…,D'-1. For v ∈ K^{D'} we write v_j for the
component of v in slot j, and for b ∈ K we write [b]_j for the vector with b in slot j and 0 in the other
slots. For an operator X on K let X ⊗ I_{D'} be the operator on K^{D'} which acts as X in every slot."

Definition 4.3 (the step with a tail). "Let 0 < τ ≤ 1 - ‖t‖ and ϱ ∈ (0,1], let D ≥ 2d+2 and m ≥ 0 be integers,
and let ω_1,…,ω_{D-2} be complex numbers with

  |ω_j| ≤ τ/2 (1 ≤ j ≤ D-2),   (1 - z²) ∏_{j=1}^{D-2} (1 - ω_j z) ≡ 1 (mod z^d).                     (4.1)

Put D' = D+m, and let ω_0 = -1, ω_{D-1} = 1, and ω_j = 0 for D ≤ j < D'; let ϰ_j = ϱτ/2 (0 ≤ j ≤ D-2),
ϰ_j = τ/2 (D-1 ≤ j ≤ D'-2), s_j = ∏_{k<j} ϰ_k (0 ≤ j < D'). On K^{D'} let x = t ⊗ I_{D'}, and let y be the
operator with

  (yv)_0 = -t v_0,   (yv)_j = ϰ_{j-1} v_{j-1} + ω_j t v_j (1 ≤ j < D').                               (4.2)

Let ι₋ and ι₊ be the inclusions of K into the slots 0 and D-1, that is, ι₋b = [b]_0 and ι₊b = [b]_{D-1}; let
P_± = ι_±ι_±* be the orthogonal projections of K^{D'} onto these two slots, and V = (1/√2)(ι₋ + ι₊). Let
f_{ij} = x^i y^j [e]_0 for i,j ≥ 0, let Γ be the operator on K^{D'} with Γf_{d-1,j} = f_{0,j+1} and Γf_{ij} = 0
for i < d-1 (0 ≤ j < D'), which is well defined by Lemma 4.4(b) below, and S = x + εΓ with a number ε > 0 such
that ε‖Γ‖ ≤ τ. The slots D,…,D'-1 are the tail. The block (K^{D'},S,[e]_0), together with the isometry V […], is
called a step with a tail over (K,t,e), and τ, ϱ, D, m, ω_1,…,ω_{D-2}, and ε are its parameters."

Lemma 4.2. "For every integer d ≥ 1 and every number τ_* ∈ (0,1] there are an integer D ≥ 2d+2 and complex
numbers ω_1,…,ω_{D-2} with |ω_j| ≤ τ_* (1 ≤ j ≤ D-2), (1 - z²) ∏_{j=1}^{D-2} (1 - ω_j z) ≡ 1 (mod z^d)."

Lean.
* `StepParams t e d` holds the block and the parameters except `ε`. The operators `Γ` and `S` need the basis of
  Lemma 4.4(b) and are defined in `TwoSided/Step/Structure.lean`; `ε` is an argument of `S` there.
* `ω j` is the paper's `ω_j` for `1 ≤ j ≤ D-2`; the other values of `ω : ℕ → ℂ` are not used. `mult j` is the
  paper's `ω_j` for every slot `j`: `-1` for `j = 0`, `1` for `j = D-1`, and `0` in the tail.
* `exists_multipliers` is Lemma 4.2. It is derived from `exists_factors` of `TwoSided/Step/Factors.lean`, whose
  numbers come in conjugate pairs.
* Slots are numbered by natural numbers: `slot j v` is `v_j` and `bracket j b` is `[b]_j`; both are `0` for a `j`
  which is not a slot. With this convention the formula for `y[b]_j` holds without a condition on `j`.
  `incl j : K →ₗᵢ[ℂ] K^n`, for `j : Fin n`, is the inclusion as an isometry.
* `y` is the sum of the shift and of the diagonal part, as in the proof of Lemma 4.4(a). The two formulas of (4.2)
  are the theorems `slot_y_zero` and `slot_y_succ`.
* `evalXY` is `F ↦ F(x,y)` for `F ∈ ℂ[z,u]` (Section 4.2): `ℂ[z,u]` is `ℂ[X][X]`, `z` is `C X` and `u` is `X`.
-/
import TwoSided.Common
import TwoSided.Step.Factors
import InvSubset.Blocks.Hankel
import InvSubset.IH.Nilpotent.Replace

open Polynomial ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

namespace Step

/-! ### The space `K^n` and its slots -/

section Slots

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {n : ℕ}

/-- `K^n`, the orthogonal sum of `n` copies of `K`. -/
abbrev Slots (K : Type*) (n : ℕ) : Type _ := PiLp 2 fun _ : Fin n => K

/-- `v ↦ v_j`, the component in slot `j`; it is `0` if `j ≥ n`. -/
def slot (j : ℕ) : Slots K n →L[ℂ] K :=
  if h : j < n then PiLp.proj 2 (fun _ : Fin n => K) ⟨j, h⟩ else 0

theorem slot_coe (j : Fin n) (v : Slots K n) : slot (j : ℕ) v = v j := by
  simp [slot]

theorem slot_of_lt {j : ℕ} (h : j < n) (v : Slots K n) : slot j v = v ⟨j, h⟩ := by
  simp [slot, h]

theorem slot_of_le {j : ℕ} (h : n ≤ j) (v : Slots K n) : slot j v = 0 := by
  simp [slot, not_lt.2 h]

theorem slots_ext {v w : Slots K n} (h : ∀ j, j < n → slot j v = slot j w) : v = w := by
  ext j
  rw [← slot_coe, ← slot_coe, h j j.2]

theorem norm_sq_eq_sum_slot (v : Slots K n) : ‖v‖ ^ 2 = ∑ j ∈ Finset.range n, ‖slot j v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_range]
  simp only [slot_coe]

/-- The operator into `K^n` with the given components. -/
def ofSlots {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : ℕ → E →L[ℂ] K) :
    E →L[ℂ] Slots K n :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin n => K).symm : (Fin n → K) →L[ℂ] Slots K n) ∘L
    ContinuousLinearMap.pi fun j : Fin n => A j

theorem slot_ofSlots {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : ℕ → E →L[ℂ] K)
    {j : ℕ} (h : j < n) (v : E) : slot j (ofSlots (n := n) A v) = A j v := by
  rw [slot_of_lt h]; rfl

/-- `b ↦ [b]_j`, the vector with `b` in slot `j` and `0` in the other slots, for `j : ℕ`; it is `0` if
`j ≥ n`. -/
def bracket (j : ℕ) : K →L[ℂ] Slots K n :=
  ofSlots fun k => if k = j then ContinuousLinearMap.id ℂ K else 0

theorem slot_bracket (k j : ℕ) (b : K) :
    slot k (bracket (n := n) j b) = if k = j ∧ k < n then b else 0 := by
  by_cases hk : k < n
  · rw [bracket, slot_ofSlots _ hk]
    by_cases h : k = j <;> simp [h, hk]
    intro h'; exact absurd (h ▸ hk) (not_lt.2 h')
  · rw [slot_of_le (not_lt.1 hk), ite_eq_right fun h => hk h.2]

theorem slot_bracket_self {j : ℕ} (hj : j < n) (b : K) : slot j (bracket (n := n) j b) = b := by
  rw [slot_bracket, ite_eq_left ⟨rfl, hj⟩]

theorem slot_bracket_ne {k j : ℕ} (h : k ≠ j) (b : K) : slot k (bracket (n := n) j b) = 0 := by
  rw [slot_bracket, ite_eq_right fun h' => h h'.1]

theorem bracket_of_le {j : ℕ} (hj : n ≤ j) (b : K) : bracket (n := n) j b = 0 :=
  slots_ext fun k hk => by rw [slot_bracket_ne (by omega), map_zero]

theorem norm_bracket {j : ℕ} (hj : j < n) (b : K) : ‖bracket (n := n) j b‖ = ‖b‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_slot,
    Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj) fun k _ hk => by
      rw [slot_bracket_ne hk]; simp, slot_bracket_self hj]

/-- `v = Σ_j [v_j]_j`. -/
theorem sum_bracket_slot (v : Slots K n) : ∑ j ∈ Finset.range n, bracket j (slot j v) = v := by
  refine slots_ext fun k hk => ?_
  rw [map_sum, Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk) fun j _ hj =>
    slot_bracket_ne hj.symm _, slot_bracket_self hk]

/-- The inclusion `b ↦ [b]_j` of `K` into slot `j`, as a linear isometry. -/
def incl (j : Fin n) : K →ₗᵢ[ℂ] Slots K n where
  toLinearMap := (bracket (n := n) (j : ℕ) : K →L[ℂ] Slots K n).toLinearMap
  norm_map' b := norm_bracket j.2 b

@[simp] theorem incl_apply (j : Fin n) (b : K) : incl j b = bracket (n := n) (j : ℕ) b := rfl

theorem incl_toContinuousLinearMap (j : Fin n) :
    (incl j : K →ₗᵢ[ℂ] Slots K n).toContinuousLinearMap = bracket (j : ℕ) := rfl

/-- `⟨[b]_j, v⟩ = ⟨b, v_j⟩`. -/
theorem inner_bracket (j : ℕ) (b : K) (v : Slots K n) : ⟪bracket j b, v⟫_ℂ = ⟪b, slot j v⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [← slot_coe]
  rw [← Finset.sum_range fun k => ⟪slot k (bracket (n := n) j b), slot k v⟫_ℂ]
  by_cases hj : j < n
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj) fun k _ hk => by
      rw [slot_bracket_ne hk, inner_zero_left], slot_bracket_self hj]
  · rw [bracket_of_le (not_lt.1 hj), slot_of_le (not_lt.1 hj)]
    simp

/-- The adjoint of `b ↦ [b]_j` is `v ↦ v_j`. -/
theorem adjoint_bracket [CompleteSpace K] (j : ℕ) :
    adjoint (bracket j : K →L[ℂ] Slots K n) = slot j := by
  refine ((eq_adjoint_iff _ _).2 fun v b => ?_).symm
  rw [← inner_conj_symm, ← inner_bracket, inner_conj_symm]

/-- `X ⊗ I_n`, the operator which acts as `X` in every slot. -/
def ampl (n : ℕ) (X : K →L[ℂ] K) : Slots K n →L[ℂ] Slots K n := piOp fun _ => X

@[simp] theorem slot_ampl (X : K →L[ℂ] K) (j : ℕ) (v : Slots K n) :
    slot j (ampl n X v) = X (slot j v) := by
  by_cases h : j < n
  · rw [slot_of_lt h, slot_of_lt h]; rfl
  · rw [slot_of_le (not_lt.1 h), slot_of_le (not_lt.1 h), map_zero]

theorem slot_ampl_pow (X : K →L[ℂ] K) (i j : ℕ) (v : Slots K n) :
    slot j ((ampl n X ^ i) v) = (X ^ i) (slot j v) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', pow_succ', clm_mul_apply, clm_mul_apply, slot_ampl, ih]

/-- `(X ⊗ I_n)[b]_j = [Xb]_j`. -/
theorem ampl_bracket (X : K →L[ℂ] K) (j : ℕ) (b : K) :
    ampl n X (bracket j b) = bracket j (X b) :=
  slots_ext fun k _ => by
    rw [slot_ampl, slot_bracket, slot_bracket]; split_ifs <;> simp

theorem norm_ampl_le (X : K →L[ℂ] K) : ‖ampl n X‖ ≤ ‖X‖ :=
  norm_le_of_piOp (T := fun _ => X) (norm_nonneg _) (fun _ _ => rfl) fun _ => le_rfl

theorem sum_le_sum_of_eq_zero {A B : Finset ℕ} {F : ℕ → ℝ} (h0 : ∀ j, 0 ≤ F j)
    (h : ∀ j ∈ A, j ∉ B → F j = 0) : ∑ j ∈ A, F j ≤ ∑ j ∈ B, F j := by
  rw [← Finset.sum_filter_of_ne (s := A) (p := (· ∈ B)) fun j hj hne => by
    by_contra hB; exact hne (h j hj hB)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => (Finset.mem_filter.1 hj).2) fun j _ _ => h0 j

/-- An operator whose components satisfy `‖(Av)_j‖ ≤ M ‖v_{σ(j)}‖` for an injective `σ`, for the `j` in a set of
slots, and `(Av)_j = 0` for the others, has norm at most `M`. -/
theorem opNorm_le_of_slot {A : Slots K n →L[ℂ] Slots K n} {M : ℝ} (hM : 0 ≤ M) (s : Finset ℕ)
    (σ : ℕ → ℕ) (hσ : Set.InjOn σ s) (h0 : ∀ v, ∀ j < n, j ∉ s → slot j (A v) = 0)
    (h : ∀ v, ∀ j ∈ s, ‖slot j (A v)‖ ≤ M * ‖slot (σ j) v‖) : ‖A‖ ≤ M := by
  refine A.opNorm_le_bound hM fun v => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, norm_sq_eq_sum_slot]
  calc ∑ j ∈ Finset.range n, ‖slot j (A v)‖ ^ 2
      ≤ ∑ j ∈ s, ‖slot j (A v)‖ ^ 2 := by
        refine sum_le_sum_of_eq_zero (fun _ => sq_nonneg _) fun j hj hs => ?_
        rw [h0 v j (Finset.mem_range.1 hj) hs]; simp
    _ ≤ ∑ j ∈ s, M ^ 2 * ‖slot (σ j) v‖ ^ 2 := Finset.sum_le_sum fun j hj => by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h v j hj) 2
    _ = M ^ 2 * ∑ k ∈ s.image σ, ‖slot k v‖ ^ 2 := by rw [Finset.sum_image hσ, Finset.mul_sum]
    _ ≤ M ^ 2 * ‖v‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [norm_sq_eq_sum_slot]
        refine sum_le_sum_of_eq_zero (fun _ => sq_nonneg _) fun j _ hs => ?_
        rw [slot_of_le (by simpa using hs)]; simp

end Slots

/-! ### `F(x,y)` for commuting operators -/

section EvalPair

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- `F ↦ F(x,y)` for `F ∈ ℂ[z,u] = ℂ[X][X]` and commuting `x`, `y`: the ring homomorphism with `C p ↦ p(x)` and
`X ↦ y`. -/
def evalPair (x y : A) (h : Commute x y) : ℂ[X][X] →+* A :=
  eval₂RingHom' (aeval x : ℂ[X] →ₐ[ℂ] A).toRingHom y fun p => by
    change Commute (aeval x p) y
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_left hq
    | monomial n a =>
      rw [aeval_monomial]; exact Commute.mul_left (Algebra.commutes a y) (h.pow_left n)

variable {x y : A} {h : Commute x y}

@[simp] theorem evalPair_C (p : ℂ[X]) : evalPair x y h (C p) = aeval x p := by
  simp [evalPair, eval₂RingHom']

/-- `u ↦ y` -/
@[simp] theorem evalPair_X : evalPair x y h X = y := by
  simp [evalPair, eval₂RingHom']

/-- `z ↦ x` -/
theorem evalPair_C_X : evalPair x y h (C X) = x := by simp

theorem evalPair_C_C (a : ℂ) : evalPair x y h (C (C a)) = algebraMap ℂ A a := by simp

/-- `z^i u^j ↦ x^i y^j` -/
theorem evalPair_monomial (i j : ℕ) : evalPair x y h (C (X ^ i) * X ^ j) = x ^ i * y ^ j := by simp

end EvalPair

/-! ### Lemma 4.2 -/

section Multipliers

/-- `∏_{j=1}^n a_j = ∏_{i<n} a_{i+1}` -/
theorem prod_Icc_one {M : Type*} [CommMonoid M] (a : ℕ → M) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, a j = ∏ i ∈ Finset.range n, a (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

/-- `∏_{i<2ν} a_i = ∏_{ℓ<ν} a_{2ℓ} a_{2ℓ+1}` -/
theorem prod_range_two_mul {M : Type*} [CommMonoid M] (a : ℕ → M) (ν : ℕ) :
    ∏ i ∈ Finset.range (2 * ν), a i = ∏ ℓ ∈ Finset.range ν, a (2 * ℓ) * a (2 * ℓ + 1) := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    rw [show 2 * (ν + 1) = 2 * ν + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, mul_assoc]

/-- **`lem:factors` (Lemma 4.2).** For every `d ≥ 1` and every `τ ∈ (0, 1]` (the paper's `τ_*`) there are `D ≥ 2d+2`
and complex numbers `ω_1, …, ω_{D-2}` with `|ω_j| ≤ τ` and `(1 - z²) ∏_j (1 - ω_j z) ≡ 1` modulo `z^d`. The numbers
are those of `exists_factors` and their conjugates, so that even `|ω_j| ≤ τ/2`. -/
theorem exists_multipliers (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ (D : ℕ) (ω : ℕ → ℂ), 2 * d + 2 ≤ D ∧ (∀ j, 1 ≤ j → j ≤ D - 2 → ‖ω j‖ ≤ τ) ∧
      (X : ℂ[X]) ^ d ∣ (1 - X ^ 2) * ∏ j ∈ Finset.Icc 1 (D - 2), (1 - C (ω j) * X) - 1 := by
  obtain ⟨ν, w, hν, hw, hdvd⟩ := exists_factors d hd τ hτ0 hτ1
  -- `w` extended by `0`, and the family `w_0, w̄_0, w_1, w̄_1, …`
  set w' : ℕ → ℂ := fun ℓ => if h : ℓ < ν then w ⟨ℓ, h⟩ else 0 with hw'
  set a : ℕ → ℂ := fun i => if i % 2 = 0 then w' (i / 2) else starRingEnd ℂ (w' (i / 2)) with ha
  have h1 (ℓ : ℕ) : ‖w' ℓ‖ ≤ τ := by
    simp only [hw']
    split_ifs with h
    · exact (hw _).trans (by linarith)
    · rw [norm_zero]; exact hτ0.le
  refine ⟨2 * ν + 2, fun j => a (j - 1), by omega, fun j _ _ => ?_, ?_⟩
  · simp only [ha]
    split_ifs
    · exact h1 _
    · rw [RCLike.norm_conj]; exact h1 _
  · have h2 : ∏ j ∈ Finset.Icc 1 (2 * ν + 2 - 2), (1 - C (a (j - 1)) * X : ℂ[X]) =
        ∏ ℓ : Fin ν, ((1 - C (w ℓ) * X) * (1 - C (starRingEnd ℂ (w ℓ)) * X)) := by
      rw [show 2 * ν + 2 - 2 = 2 * ν by omega, prod_Icc_one, prod_range_two_mul, Finset.prod_range]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      have h3 : (2 * (ℓ : ℕ) + 1) / 2 = ℓ := by omega
      simp [ha, hw', h3]
    rw [h2]; exact hdvd

end Multipliers

end Step

/-! ### The parameters of a step -/

/-- **Definition 4.3**, the block and the parameters `τ, ϱ, D, m, ω_1, …, ω_{D-2}`; the last parameter `ε` is an
argument of `StepParams.S`. The two conditions (4.1) are `ω_le` and `factors`. The values of `ω` outside
`1, …, D-2` are not used; `StepParams.mult j` is the paper's `ω_j` for every slot `j`. -/
structure StepParams {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (t : K →L[ℂ] K) (e : K)
    (d : ℕ) where
  block : IsBlock t e d
  e_norm : ‖e‖ = 1
  norm_t_lt : ‖t‖ < 1
  τ : ℝ
  τ_pos : 0 < τ
  τ_le : τ ≤ 1 - ‖t‖
  ϱ : ℝ
  ϱ_pos : 0 < ϱ
  ϱ_le : ϱ ≤ 1
  D : ℕ
  D_ge : 2 * d + 2 ≤ D
  m : ℕ
  ω : ℕ → ℂ
  ω_le : ∀ j, 1 ≤ j → j ≤ D - 2 → ‖ω j‖ ≤ τ / 2
  factors : (X : ℂ[X]) ^ d ∣ (1 - X ^ 2) * ∏ j ∈ Finset.Icc 1 (D - 2), (1 - C (ω j) * X) - 1

namespace StepParams

open Step

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ}
  (p : StepParams t e d)

/-- `D' = D + m`, the number of slots -/
def D' : ℕ := p.D + p.m

/-- The space `K^{D'}` of the step -/
abbrev Space (_p : StepParams t e d) : Type _ := Slots K _p.D'

/-- The weight `ϰ_j`: `ϱτ/2` for `j ≤ D-2` and `τ/2` for `j ≥ D-1`. (The paper uses it for `j ≤ D'-2`.) -/
def ϰ (j : ℕ) : ℝ := if j + 2 ≤ p.D then p.ϱ * (p.τ / 2) else p.τ / 2

/-- `s_j = ∏_{k<j} ϰ_k` -/
def s (j : ℕ) : ℝ := ∏ k ∈ Finset.range j, p.ϰ k

/-- **`ω_j` for every slot `j`**: `ω_0 = -1`, `ω_{D-1} = 1`, `ω_j = 0` for `j ≥ D`, and the parameter `ω j` for
`1 ≤ j ≤ D-2`. It is the multiple of `t` by which `y` acts in slot `j` (the table after Definition 4.3). -/
def mult (j : ℕ) : ℂ :=
  if j = 0 then -1 else if j + 1 < p.D then p.ω j else if j + 1 = p.D then 1 else 0

/-- `x = t ⊗ I_{D'}` -/
def x : p.Space →L[ℂ] p.Space := ampl p.D' t

/-- The part of `y` which moves slot `j` to slot `j+1`. -/
def shiftPart : p.Space →L[ℂ] p.Space :=
  ofSlots fun j => if j = 0 then 0 else (p.ϰ (j - 1) : ℂ) • slot (j - 1)

/-- The diagonal part of `y`: `ω_j t` in slot `j`. -/
def diagPart : p.Space →L[ℂ] p.Space := ofSlots fun j => p.mult j • (t ∘L slot j)

/-- **The operator `y`** of (4.2). The two formulas of (4.2) are the theorems `slot_y_zero` and `slot_y_succ`. -/
def y : p.Space →L[ℂ] p.Space := p.shiftPart + p.diagPart

/-- `ι₋ b = [b]_0` -/
def ιm : K →ₗᵢ[ℂ] p.Space := incl ⟨0, by have := p.D_ge; unfold D'; omega⟩

/-- `ι₊ b = [b]_{D-1}` -/
def ιp : K →ₗᵢ[ℂ] p.Space := incl ⟨p.D - 1, by have := p.D_ge; unfold D'; omega⟩

/-- `V = (1/√2)(ι₋ + ι₊)`. It is an isometry by Lemma 4.6 (`Viso` in `TwoSided/Step/SepLevel.lean`). -/
def V : K →L[ℂ] p.Space :=
  ((√2 : ℝ) : ℂ)⁻¹ • (p.ιm.toContinuousLinearMap + p.ιp.toContinuousLinearMap)

/-- `P₋ = ι₋ι₋*` -/
def Pm [CompleteSpace K] : p.Space →L[ℂ] p.Space :=
  p.ιm.toContinuousLinearMap ∘L adjoint p.ιm.toContinuousLinearMap

/-- `P₊ = ι₊ι₊*` -/
def Pp [CompleteSpace K] : p.Space →L[ℂ] p.Space :=
  p.ιp.toContinuousLinearMap ∘L adjoint p.ιp.toContinuousLinearMap

/-- `f_{ij} = x^i y^j [e]_0`, for all `i, j ≥ 0` -/
def f (i j : ℕ) : p.Space := (p.x ^ i) ((p.y ^ j) (bracket 0 e))

/-! ### First consequences -/

theorem D'_eq : p.D' = p.D + p.m := rfl

theorem D_le_D' : p.D ≤ p.D' := Nat.le_add_right _ _

include p in
theorem d_pos : 0 < d := p.block.1

theorem four_le_D : 4 ≤ p.D := by have := p.d_pos; have := p.D_ge; omega

theorem D'_pos : 0 < p.D' := by have := p.four_le_D; unfold D'; omega

theorem τ_le_one : p.τ ≤ 1 := p.τ_le.trans (by linarith [norm_nonneg t])

theorem ϰ_of_le {j : ℕ} (h : j + 2 ≤ p.D) : p.ϰ j = p.ϱ * (p.τ / 2) := ite_eq_left h

theorem ϰ_of_ge {j : ℕ} (h : p.D ≤ j + 1) : p.ϰ j = p.τ / 2 := ite_eq_right (by omega)

theorem ϰ_pos (j : ℕ) : 0 < p.ϰ j := by
  have := p.τ_pos
  have := p.ϱ_pos
  unfold ϰ
  split_ifs <;> positivity

theorem ϰ_le (j : ℕ) : p.ϰ j ≤ p.τ / 2 := by
  unfold ϰ
  split_ifs
  · exact mul_le_of_le_one_left (half_pos p.τ_pos).le p.ϱ_le
  · exact le_rfl

@[simp] theorem s_zero : p.s 0 = 1 := by simp [s]

/-- `s_{j+1} = s_j ϰ_j` -/
theorem s_succ (j : ℕ) : p.s (j + 1) = p.s j * p.ϰ j := Finset.prod_range_succ _ _

theorem s_pos (j : ℕ) : 0 < p.s j := Finset.prod_pos fun k _ => p.ϰ_pos k

@[simp] theorem mult_zero : p.mult 0 = -1 := by simp [mult]

/-- `mult j = ω j` for `1 ≤ j ≤ D-2` -/
theorem mult_of_lt {j : ℕ} (h1 : 1 ≤ j) (h2 : j + 1 < p.D) : p.mult j = p.ω j := by
  rw [mult, ite_eq_right (by omega), ite_eq_left h2]

theorem mult_last : p.mult (p.D - 1) = 1 := by
  have := p.four_le_D
  rw [mult, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem mult_tail {j : ℕ} (h : p.D ≤ j) : p.mult j = 0 := by
  have := p.four_le_D
  rw [mult, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- (4.1), first condition -/
theorem norm_mult_le {j : ℕ} (h1 : 1 ≤ j) (h2 : j + 1 < p.D) : ‖p.mult j‖ ≤ p.τ / 2 := by
  rw [p.mult_of_lt h1 h2]
  exact p.ω_le j h1 (by omega)

theorem norm_mult_le_one (j : ℕ) : ‖p.mult j‖ ≤ 1 := by
  have h0 := p.τ_le_one
  rcases j.eq_zero_or_pos with rfl | h1
  · simp
  rcases lt_trichotomy (j + 1) p.D with h | h | h
  · exact (p.norm_mult_le h1 h).trans (by linarith)
  · rw [show j = p.D - 1 by omega, mult_last, norm_one]
  · rw [p.mult_tail (by omega), norm_zero]
    exact zero_le_one

/-- The polynomial `∏_{k<D} (1 - ω_k z)` is the one on the left of the congruence in (4.1). -/
theorem prod_mult : ∏ k ∈ Finset.range p.D, (1 - C (p.mult k) * X : ℂ[X]) =
    (1 - X ^ 2) * ∏ j ∈ Finset.Icc 1 (p.D - 2), (1 - C (p.ω j) * X) := by
  have hD := p.four_le_D
  obtain ⟨n, hn⟩ : ∃ n, p.D = n + 2 := ⟨p.D - 2, by omega⟩
  have h1 : p.mult (n + 1) = 1 := by
    have := p.mult_last
    rwa [show p.D - 1 = n + 1 by omega] at this
  rw [prod_Icc_one, show p.D - 2 = n by omega, hn, Finset.prod_range_succ, Finset.prod_range_succ', h1,
    mult_zero, Finset.prod_congr rfl fun k hk => by
      rw [p.mult_of_lt (j := k + 1) (by omega) (by have := Finset.mem_range.1 hk; omega)]]
  rw [C_neg, C_1]
  ring

@[simp] theorem slot_x (j : ℕ) (v : p.Space) : slot j (p.x v) = t (slot j v) := slot_ampl t j v

theorem slot_x_pow (i j : ℕ) (v : p.Space) : slot j ((p.x ^ i) v) = (t ^ i) (slot j v) :=
  slot_ampl_pow t i j v

theorem x_bracket (j : ℕ) (b : K) : p.x (bracket j b) = bracket j (t b) := ampl_bracket t j b

theorem x_pow_bracket (i j : ℕ) (b : K) : (p.x ^ i) (bracket j b) = bracket j ((t ^ i) b) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', pow_succ', clm_mul_apply, clm_mul_apply, ih, x_bracket]

/-- `x^d = 0` -/
theorem x_pow_d : p.x ^ d = 0 := by
  refine ContinuousLinearMap.ext fun v => slots_ext fun j _ => ?_
  rw [slot_x_pow, p.block.2.2.1]; simp

/-! ### The equations (4.2) -/

/-- (4.2), first formula: `(yv)_0 = -t v_0`. -/
theorem slot_y_zero (v : p.Space) : slot 0 (p.y v) = -t (slot 0 v) := by
  rw [y, add_apply, map_add, shiftPart, diagPart, slot_ofSlots _ p.D'_pos, slot_ofSlots _ p.D'_pos]
  simp

/-- (4.2), second formula, for the slot `j+1`: `(yv)_{j+1} = ϰ_j v_j + ω_{j+1} t v_{j+1}`. -/
theorem slot_y_succ {j : ℕ} (hj : j + 1 < p.D') (v : p.Space) :
    slot (j + 1) (p.y v) = (p.ϰ j : ℂ) • slot j v + p.mult (j + 1) • t (slot (j + 1) v) := by
  rw [y, add_apply, map_add, shiftPart, diagPart, slot_ofSlots _ hj, slot_ofSlots _ hj]
  simp

/-! ### `ι₋`, `ι₊`, `V`, `P_±` -/

@[simp] theorem ιm_apply (b : K) : p.ιm b = bracket 0 b := rfl

@[simp] theorem ιp_apply (b : K) : p.ιp b = bracket (p.D - 1) b := rfl

/-- `ι₋* v = v_0` -/
theorem adjoint_ιm [CompleteSpace K] : adjoint p.ιm.toContinuousLinearMap = slot 0 :=
  adjoint_bracket 0

/-- `ι₊* v = v_{D-1}` -/
theorem adjoint_ιp [CompleteSpace K] : adjoint p.ιp.toContinuousLinearMap = slot (p.D - 1) :=
  adjoint_bracket (p.D - 1)

theorem V_apply (b : K) :
    p.V b = ((√2 : ℝ) : ℂ)⁻¹ • (bracket 0 b + bracket (p.D - 1) b) := rfl

theorem Pm_apply [CompleteSpace K] (v : p.Space) : p.Pm v = bracket 0 (slot 0 v) := by
  rw [Pm, adjoint_ιm]; rfl

theorem Pp_apply [CompleteSpace K] (v : p.Space) : p.Pp v = bracket (p.D - 1) (slot (p.D - 1) v) := by
  rw [Pp, adjoint_ιp]; rfl

end StepParams

end TwoSided
