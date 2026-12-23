/-
TwoSided/Step/NormalForm.lean — the forms `β^ε_Ω`, which are the forms balanced for `x + εΓ`.

Paper labels: `one:lem:normalform` (Lemma 4.8), `lem:joining` (Lemma 4.1), `one:lem:structure` (Lemma 4.4),
`one:def:step` (Definition 4.3), `lem:hankel` (Lemma 2.3), `subsec:step-form` (Section 4.2).

Paper (`two_sided.tex`), Section 4.2: "Let 𝓜 be the set of the monomials z^i u^j with 0 ≤ i < d and 0 ≤ j < D'.
[…] A function Ω: 𝓜 → ℂ is extended to a linear functional on ℂ[z,u] by Ω(z^i u^j) = 0 if i ≥ d or j ≥ D'."

Lemma 4.8. "Let x, y, Γ, and the basis (f_{ij}) be as in Definition 4.3; they do not depend on the number ε of that
definition. For Ω: 𝓜 → ℂ and a number ε ≥ 0 let β^ε_Ω be the bilinear form on K^{D'} with

  β^ε_Ω(f_{ij}, f_{i'j'}) = Ω(z^{i+i'} u^{j+j'})  if i+i' < d,   ε Ω(z^{i+i'-d} u^{j+j'+1})  if i+i' ≥ d
                                                                       (0 ≤ i,i' < d, 0 ≤ j,j' < D').

 (a) For every ε > 0, the forms β^ε_Ω, Ω: 𝓜 → ℂ, are exactly the bilinear forms on K^{D'} which are balanced for
     x + εΓ. In particular, for the number ε of the step they are the forms which are balanced for S.
 (b) β^0_Ω is balanced for x and for y, and β^0_Ω(F(x,y)[e]_0, G(x,y)[e]_0) = Ω(FG) for all F,G ∈ ℂ[z,u]. In
     particular, β^0_Ω is symmetric.
 (c) β^ε_Ω = β^0_Ω + ε γ_Ω for every ε ≥ 0, with the form γ_Ω = β^1_Ω - β^0_Ω, which does not depend on ε."

Lean.
* The first part is for any complex vector space with a basis `b` indexed by `Fin d × Fin D'` and a pair `x`, `y` as
  in Lemma 4.1 (`IsChainPair b x y`), and for complex `ε`; no norm occurs. The second part, in the namespace
  `StepParams`, is the statement for the step.
* `Ω` is a function `ℕ → ℕ → ℂ`, of which only the values at `(i,j)` with `i < d`, `j < D'` are used: `cutOff d D' Ω`
  is its extension by `0`, and `functional d D' Ω : ℂ[X][X] →ₗ[ℂ] ℂ` is the linear functional.
* `normalForm b ε Ω` is `β^ε_Ω`, `gammaForm b Ω` is `γ_Ω`.
* (a): `normalForm_balanced` (for every `ε`), `eq_normalForm` (the converse, for `ε ≠ 0`), and for the step
  `isBalanced_S_iff`; `normalForm_zero_left` recovers `Ω`, so that different functions on `𝓜` give different forms.
* (b): `normalForm_zero_balanced_x`, `normalForm_zero_balanced_y`, `normalForm_zero_evalPair`; `normalForm_symm` (for
  every `ε`). (c): `normalForm_eq_add`.
-/
import TwoSided.Step.Structure

open Polynomial ContinuousLinearMap Module

noncomputable section

namespace TwoSided

open InvSubset

namespace Step

/-! ### The functional `Ω` -/

/-- `Ω` on the monomials: `Ω(z^i u^j)`, which is `0` if `i ≥ d` or `j ≥ D'`. -/
def cutOff (d D' : ℕ) (Ω : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ := if i < d ∧ j < D' then Ω i j else 0

theorem cutOff_of_lt {d D' : ℕ} (Ω : ℕ → ℕ → ℂ) {i j : ℕ} (hi : i < d) (hj : j < D') :
    cutOff d D' Ω i j = Ω i j := ite_eq_left ⟨hi, hj⟩

theorem cutOff_of_le_left {d : ℕ} (D' : ℕ) (Ω : ℕ → ℕ → ℂ) {i : ℕ} (hi : d ≤ i) (j : ℕ) :
    cutOff d D' Ω i j = 0 := ite_eq_right fun h => absurd h.1 (not_lt.2 hi)

theorem cutOff_of_le_right (d : ℕ) {D' : ℕ} (Ω : ℕ → ℕ → ℂ) (i : ℕ) {j : ℕ} (hj : D' ≤ j) :
    cutOff d D' Ω i j = 0 := ite_eq_right fun h => absurd h.2 (not_lt.2 hj)

/-- **`Ω` as a linear functional on `ℂ[z,u]`.** -/
def functional (d D' : ℕ) (Ω : ℕ → ℕ → ℂ) : ℂ[X][X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum fun j => symbolEval fun i => cutOff d D' Ω i j

/-- `Ω(a z^i u^j) = a Ω(z^i u^j)` -/
@[simp] theorem functional_monomial (d D' : ℕ) (Ω : ℕ → ℕ → ℂ) (i j : ℕ) (a : ℂ) :
    functional d D' Ω (monomial j (monomial i a)) = a * cutOff d D' Ω i j := by
  rw [functional, Polynomial.lsum_apply, sum_monomial_index _ _ (by simp), symbolEval_monomial]

/-- Two linear functionals on `ℂ[z,u]` which agree on the monomials are equal. -/
theorem linearMap_ext_monomial {M : Type*} [AddCommMonoid M] [Module ℂ M] {A B : ℂ[X][X] →ₗ[ℂ] M}
    (h : ∀ i j a, A (monomial j (monomial i a)) = B (monomial j (monomial i a))) : A = B := by
  refine LinearMap.ext fun F => ?_
  induction F using Polynomial.induction_on' with
  | add F G hF hG => rw [map_add, map_add, hF, hG]
  | monomial j q =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [map_add, map_add, map_add, hq, hr]
    | monomial i a => exact h i j a

/-! ### The forms `β^ε_Ω` -/

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {d D' : ℕ} (b : Basis (Fin d × Fin D') ℂ V)

/-- The value `β^ε_Ω(f_{ij}, f_{i'j'})`. -/
def normalEntry (d D' : ℕ) (ε : ℂ) (Ω : ℕ → ℕ → ℂ) (i j i' j' : ℕ) : ℂ :=
  if i + i' < d then cutOff d D' Ω (i + i') (j + j') else ε * cutOff d D' Ω (i + i' - d) (j + j' + 1)

/-- **The form `β^ε_Ω`** of Lemma 4.8. -/
def normalForm (ε : ℂ) (Ω : ℕ → ℕ → ℂ) : V →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
  Matrix.toLinearMap₂ b b (Matrix.of fun k l => normalEntry d D' ε Ω k.1 k.2 l.1 l.2)

/-- The defining formula; for `i, i' < d` and all `j, j' ≥ 0`. -/
theorem normalForm_apply (ε : ℂ) (Ω : ℕ → ℕ → ℂ) {i i' : ℕ} (hi : i < d) (hi' : i' < d) (j j' : ℕ) :
    normalForm b ε Ω (extBasis b i j) (extBasis b i' j') = normalEntry d D' ε Ω i j i' j' := by
  by_cases hj : j < D'
  · by_cases hj' : j' < D'
    · have := Matrix.toLinearMap₂_apply_basis b b
        (Matrix.of fun k l => normalEntry d D' ε Ω k.1 k.2 l.1 l.2) (⟨i, hi⟩, ⟨j, hj⟩) (⟨i', hi'⟩, ⟨j', hj'⟩)
      rw [extBasis, dite_eq_left ⟨hi, hj⟩, extBasis, dite_eq_left ⟨hi', hj'⟩, normalForm, this]
      rfl
    · rw [extBasis_of_le_right b _ (not_lt.1 hj'), map_zero, normalEntry, cutOff_of_le_right _ _ _ (by omega),
        cutOff_of_le_right _ _ _ (by omega)]
      simp
  · rw [extBasis_of_le_right b _ (not_lt.1 hj), map_zero, LinearMap.zero_apply, normalEntry,
      cutOff_of_le_right _ _ _ (by omega), cutOff_of_le_right _ _ _ (by omega)]
    simp

/-- For `ε = 0` the first line of the definition holds for all `i, i', j, j' ≥ 0`. -/
theorem normalForm_zero_apply (Ω : ℕ → ℕ → ℂ) (i j i' j' : ℕ) :
    normalForm b 0 Ω (extBasis b i j) (extBasis b i' j') = cutOff d D' Ω (i + i') (j + j') := by
  by_cases hi : i < d
  · by_cases hi' : i' < d
    · rw [normalForm_apply b 0 Ω hi hi', normalEntry]
      split_ifs with h
      · rfl
      · rw [zero_mul, cutOff_of_le_left _ _ (not_lt.1 h)]
    · rw [extBasis_of_le_left b (not_lt.1 hi'), map_zero, cutOff_of_le_left _ _ (by omega)]
  · rw [extBasis_of_le_left b (not_lt.1 hi), map_zero, LinearMap.zero_apply, cutOff_of_le_left _ _ (by omega)]

/-- Two bilinear forms which agree at the vectors `f_{ij}` are equal. -/
theorem form_ext {β γ : V →ₗ[ℂ] V →ₗ[ℂ] ℂ}
    (h : ∀ i j i' j', i < d → j < D' → i' < d → j' < D' →
      β (extBasis b i j) (extBasis b i' j') = γ (extBasis b i j) (extBasis b i' j')) : β = γ := by
  refine LinearMap.ext_basis b b fun k l => ?_
  have := h k.1 k.2 l.1 l.2 k.1.2 k.2.2 l.1.2 l.2.2
  rwa [extBasis_coe, extBasis_coe] at this

/-- `β(Av,w) = β(v,Aw)` for all `v, w` if this holds for the vectors `f_{ij}`. -/
theorem balanced_of_basis {β : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} {A : V →ₗ[ℂ] V}
    (h : ∀ i j i' j', i < d → j < D' → i' < d → j' < D' →
      β (A (extBasis b i j)) (extBasis b i' j') = β (extBasis b i j) (A (extBasis b i' j'))) (v w : V) :
    β (A v) w = β v (A w) :=
  LinearMap.congr_fun₂ (form_ext b (β := β.comp A) (γ := β.compl₂ A) h) v w

/-- **Lemma 4.8(b)**, last sentence, for every `ε`: `β^ε_Ω` is symmetric. -/
theorem normalForm_symm (ε : ℂ) (Ω : ℕ → ℕ → ℂ) (v w : V) :
    normalForm b ε Ω v w = normalForm b ε Ω w v := by
  refine LinearMap.congr_fun₂ (form_ext b (γ := (normalForm b ε Ω).flip) fun i j i' j' hi _ hi' _ => ?_) v w
  rw [LinearMap.flip_apply, normalForm_apply b ε Ω hi hi', normalForm_apply b ε Ω hi' hi, normalEntry,
    normalEntry, add_comm i i', add_comm j j']

/-- `Ω(z^i u^j) = β^ε_Ω(f_{00}, f_{ij})`: the form determines the function on `𝓜`. -/
theorem normalForm_zero_left (ε : ℂ) (Ω : ℕ → ℕ → ℂ) {i j : ℕ} (hi : i < d) (hj : j < D') :
    normalForm b ε Ω (extBasis b 0 0) (extBasis b i j) = Ω i j := by
  rw [normalForm_apply b ε Ω (by omega) hi, normalEntry, zero_add, zero_add, ite_eq_left hi, cutOff_of_lt Ω hi hj]

/-! ### Part (a) -/

section Pair

variable {b} {x y : V →ₗ[ℂ] V}

/-- **Lemma 4.8(a)**, first half: `β^ε_Ω` is balanced for `x + εΓ`; this holds for every `ε`. -/
theorem normalForm_balanced (h : IsChainPair b x y) (ε : ℂ) (Ω : ℕ → ℕ → ℂ) (v w : V) :
    normalForm b ε Ω ((x + ε • joinMap b) v) w = normalForm b ε Ω v ((x + ε • joinMap b) w) := by
  refine balanced_of_basis b (fun i j i' j' hi _ hi' _ => ?_) v w
  rcases (by omega : i + 1 < d ∨ i + 1 = d) with h1 | h1 <;>
    rcases (by omega : i' + 1 < d ∨ i' + 1 = d) with h2 | h2
  · rw [h.S_of_lt ε h1, h.S_of_lt ε h2, normalForm_apply b ε Ω h1 hi', normalForm_apply b ε Ω hi h2, normalEntry,
      normalEntry, show i + 1 + i' = i + (i' + 1) by ring]
  · rw [h.S_of_lt ε h1, h.S_last ε h2, map_smul, normalForm_apply b ε Ω h1 hi',
      normalForm_apply b ε Ω hi (by omega), normalEntry, normalEntry, ite_eq_right (by omega),
      ite_eq_left (by omega), show i + 1 + i' - d = i + 0 by omega, show j + j' + 1 = j + (j' + 1) by ring,
      smul_eq_mul]
  · rw [h.S_last ε h1, h.S_of_lt ε h2, map_smul, LinearMap.smul_apply, normalForm_apply b ε Ω (by omega) hi',
      normalForm_apply b ε Ω hi h2, normalEntry, normalEntry, ite_eq_left (by omega), ite_eq_right (by omega),
      show i + (i' + 1) - d = 0 + i' by omega, show j + j' + 1 = j + 1 + j' by ring, smul_eq_mul]
  · rw [h.S_last ε h1, h.S_last ε h2, map_smul, map_smul, LinearMap.smul_apply,
      normalForm_apply b ε Ω (by omega) hi', normalForm_apply b ε Ω hi (by omega), normalEntry, normalEntry,
      ite_eq_left (by omega), ite_eq_left (by omega), show 0 + i' = i + 0 by omega,
      show j + 1 + j' = j + (j' + 1) by ring]

/-- **Lemma 4.8(a)**, second half: for `ε ≠ 0` every form which is balanced for `x + εΓ` is `β^ε_Ω`, for the function
`Ω(z^i u^j) = β(f_{00}, f_{ij})`. -/
theorem eq_normalForm (h : IsChainPair b x y) {ε : ℂ} (hε : ε ≠ 0) {β : V →ₗ[ℂ] V →ₗ[ℂ] ℂ}
    (hβ : ∀ v w, β ((x + ε • joinMap b) v) w = β v ((x + ε • joinMap b) w)) :
    β = normalForm b ε fun i j => β (extBasis b 0 0) (extBasis b i j) := by
  set S := x + ε • joinMap b with hS
  have hpow (n : ℕ) (v w : V) : β ((S ^ n) v) w = β v ((S ^ n) w) := by
    induction n generalizing v w with
    | zero => simp
    | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, hβ, ← Module.End.mul_apply, ← pow_succ', ← pow_succ]
  have hcut (i j : ℕ) : cutOff d D' (fun i j => β (extBasis b 0 0) (extBasis b i j)) i j =
      β (extBasis b 0 0) (extBasis b i j) := by
    rw [cutOff]
    split_ifs with h1
    · rfl
    · rw [show extBasis b i j = 0 from dite_eq_right h1, map_zero]
  refine form_ext b fun i j i' j' hi _ hi' _ => ?_
  rw [normalForm_apply b ε _ hi hi', normalEntry, hcut, hcut]
  -- both sides, multiplied by `ε^{j+j'}`
  refine mul_left_cancel₀ (pow_ne_zero (j + j') hε) ?_
  have h1 : ε ^ (j + j') * β (extBasis b i j) (extBasis b i' j') =
      β (extBasis b 0 0) ((S ^ (i + i' + d * (j + j'))) (extBasis b 0 0)) := by
    rw [show i + i' + d * (j + j') = (i + d * j) + (i' + d * j') by ring, pow_add S, Module.End.mul_apply, ← hpow, hS,
      h.joining_pow_apply ε hi j, h.joining_pow_apply ε hi' j', map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [h1]
  split_ifs with h2
  · rw [hS, h.joining_pow_apply ε h2, map_smul, smul_eq_mul]
  · rw [show i + i' + d * (j + j') = (i + i' - d) + d * (j + j' + 1) by rw [mul_add d (j + j')]; omega, hS,
      h.joining_pow_apply ε (by omega), map_smul, smul_eq_mul, pow_succ]
    ring

/-! ### Part (b) -/

/-- **Lemma 4.8(b)**: `β^0_Ω` is balanced for `x`. -/
theorem normalForm_zero_balanced_x (h : IsChainPair b x y) (Ω : ℕ → ℕ → ℂ) (v w : V) :
    normalForm b 0 Ω (x v) w = normalForm b 0 Ω v (x w) := by
  refine balanced_of_basis b (fun i j i' j' _ _ _ _ => ?_) v w
  rw [h.x_ext, h.x_ext, normalForm_zero_apply, normalForm_zero_apply, show i + 1 + i' = i + (i' + 1) by ring]

/-- **Lemma 4.8(b)**: `β^0_Ω` is balanced for `y`. -/
theorem normalForm_zero_balanced_y (h : IsChainPair b x y) (Ω : ℕ → ℕ → ℂ) (v w : V) :
    normalForm b 0 Ω (y v) w = normalForm b 0 Ω v (y w) := by
  refine balanced_of_basis b (fun i j i' j' _ _ _ _ => ?_) v w
  rw [h.y_ext, h.y_ext, normalForm_zero_apply, normalForm_zero_apply, show j + 1 + j' = j + (j' + 1) by ring]

variable (b) in
/-- `Σ F_{ij} f_{ij}`, for the monomials `F_{ij} z^i u^j` of `F`; it is `F(x,y)f_{00}` (`evalPair_apply`). -/
def polyVec : ℂ[X][X] →ₗ[ℂ] V :=
  Polynomial.lsum fun j => Polynomial.lsum fun i => LinearMap.toSpanSingleton ℂ V (extBasis b i j)

@[simp] theorem polyVec_monomial (i j : ℕ) (a : ℂ) :
    polyVec b (monomial j (monomial i a)) = a • extBasis b i j := by
  rw [polyVec, Polynomial.lsum_apply, sum_monomial_index _ _ (by simp), Polynomial.lsum_apply,
    sum_monomial_index _ _ (by simp), LinearMap.toSpanSingleton_apply]

/-- `β^0_Ω(Σ F_{ij}f_{ij}, Σ G_{ij}f_{ij}) = Ω(FG)` -/
theorem normalForm_zero_polyVec (Ω : ℕ → ℕ → ℂ) (F G : ℂ[X][X]) :
    normalForm b 0 Ω (polyVec b F) (polyVec b G) = functional d D' Ω (F * G) := by
  have h1 : (normalForm b 0 Ω).compl₁₂ (polyVec b) (polyVec b) =
      (LinearMap.mul ℂ ℂ[X][X]).compr₂ (functional d D' Ω) := by
    refine linearMap_ext_monomial fun i j a => linearMap_ext_monomial fun i' j' a' => ?_
    rw [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.mul_apply', monomial_mul_monomial,
      monomial_mul_monomial, functional_monomial, polyVec_monomial, polyVec_monomial, map_smul, map_smul,
      LinearMap.smul_apply, normalForm_zero_apply, smul_eq_mul, smul_eq_mul]
    ring
  exact LinearMap.congr_fun₂ h1 F G

/-- `F(x,y)f_{00} = Σ F_{ij}f_{ij}` -/
theorem evalPair_apply (h : IsChainPair b x y) (hxy : Commute x y) (F : ℂ[X][X]) :
    evalPair x y hxy F (extBasis b 0 0) = polyVec b F := by
  have hx (n i j : ℕ) : (x ^ n) (extBasis b i j) = extBasis b (i + n) j := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, h.x_ext, add_assoc]
  have hy (n i j : ℕ) : (y ^ n) (extBasis b i j) = extBasis b i (j + n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, h.y_ext, add_assoc]
  induction F using Polynomial.induction_on' with
  | add F G hF hG => rw [map_add, map_add, LinearMap.add_apply, hF, hG]
  | monomial j q =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [map_add, map_add, map_add, LinearMap.add_apply, hq, hr]
    | monomial i a =>
      rw [polyVec_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, evalPair_C, evalPair_X, aeval_monomial,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Module.End.mul_apply, hy, LinearMap.smul_apply, hx,
        zero_add, zero_add]

/-- **Lemma 4.8(b)**: `β^0_Ω(F(x,y)f_{00}, G(x,y)f_{00}) = Ω(FG)`. -/
theorem normalForm_zero_evalPair (h : IsChainPair b x y) (hxy : Commute x y) (Ω : ℕ → ℕ → ℂ) (F G : ℂ[X][X]) :
    normalForm b 0 Ω (evalPair x y hxy F (extBasis b 0 0)) (evalPair x y hxy G (extBasis b 0 0)) =
      functional d D' Ω (F * G) := by
  rw [evalPair_apply h, evalPair_apply h, normalForm_zero_polyVec]

end Pair

/-! ### Part (c) -/

/-- **The form `γ_Ω = β^1_Ω - β^0_Ω`** of Lemma 4.8(c). -/
def gammaForm (Ω : ℕ → ℕ → ℂ) : V →ₗ[ℂ] V →ₗ[ℂ] ℂ := normalForm b 1 Ω - normalForm b 0 Ω

/-- **Lemma 4.8(c)**: `β^ε_Ω = β^0_Ω + εγ_Ω`. -/
theorem normalForm_eq_add (ε : ℂ) (Ω : ℕ → ℕ → ℂ) :
    normalForm b ε Ω = normalForm b 0 Ω + ε • gammaForm b Ω := by
  refine form_ext b fun i j i' j' hi _ hi' _ => ?_
  simp only [gammaForm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    normalForm_apply b _ Ω hi hi', normalEntry]
  split_ifs <;> simp

end Step

/-! ### The step -/

namespace StepParams

open Step

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ}
  (p : StepParams t e d)

/-- `F(x,y)[e]_0 = Σ F_{ij}f_{ij}` -/
theorem evalXY_apply (F : ℂ[X][X]) : p.evalXY F (bracket 0 e) = polyVec p.fBasis F := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => rw [map_add, map_add, add_apply, hF, hG]
  | monomial j q =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [map_add, map_add, map_add, add_apply, hq, hr]
    | monomial i a =>
      rw [polyVec_monomial, extBasis_fBasis, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, evalXY_C, evalXY_X,
        aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rfl

/-- **Lemma 4.8(b)** for the step: `β^0_Ω(F(x,y)[e]_0, G(x,y)[e]_0) = Ω(FG)`. -/
theorem normalForm_zero_evalXY (Ω : ℕ → ℕ → ℂ) (F G : ℂ[X][X]) :
    normalForm p.fBasis 0 Ω (p.evalXY F (bracket 0 e)) (p.evalXY G (bracket 0 e)) =
      functional d p.D' Ω (F * G) := by
  rw [evalXY_apply, evalXY_apply, normalForm_zero_polyVec]

/-- **Lemma 4.8(b)** for the step: `β^0_Ω` is balanced for `x` and for `y`. -/
theorem isBalanced_normalForm_zero (Ω : ℕ → ℕ → ℂ) :
    IsBalanced (normalForm p.fBasis 0 Ω) p.x ∧ IsBalanced (normalForm p.fBasis 0 Ω) p.y :=
  ⟨normalForm_zero_balanced_x p.isChainPair Ω, normalForm_zero_balanced_y p.isChainPair Ω⟩

variable [FiniteDimensional ℂ K]

/-- **Lemma 4.8(a)** for the step, first half, for every real `ε`: `β^ε_Ω` is balanced for `S`. -/
theorem isBalanced_normalForm_S (ε : ℝ) (Ω : ℕ → ℕ → ℂ) :
    IsBalanced (normalForm p.fBasis ε Ω) (p.S ε) :=
  normalForm_balanced p.isChainPair ε Ω

/-- **Lemma 4.8(a)** for the step: for `ε > 0` the forms `β^ε_Ω` are exactly the forms which are balanced for `S`. -/
theorem isBalanced_S_iff {ε : ℝ} (hε : 0 < ε) (β : p.Space →ₗ[ℂ] p.Space →ₗ[ℂ] ℂ) :
    IsBalanced β (p.S ε) ↔ ∃ Ω : ℕ → ℕ → ℂ, β = normalForm p.fBasis ε Ω := by
  refine ⟨fun h => ⟨_, eq_normalForm p.isChainPair (Complex.ofReal_ne_zero.2 hε.ne') h⟩, ?_⟩
  rintro ⟨Ω, rfl⟩
  exact p.isBalanced_normalForm_S ε Ω

end StepParams

end TwoSided
