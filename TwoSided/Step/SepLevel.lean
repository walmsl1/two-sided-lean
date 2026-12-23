/-
TwoSided/Step/SepLevel.lean — the step with a tail as a separation level.

Paper labels: `lem:seplevel` (Lemma 4.6), `one:prop:nrs` (Proposition 4.5), `one:def:step` (Definition 4.3),
`one:cor:P` (Corollary 4.10), `def:normtower` (Definition 3.1).

  Lemma 4.6 (a separation level). "For the step of Definition 4.3, with V = (1/√2)(ι₋ + ι₊) as there, let
     W^± = √2 ι_±*,   Φ(X) = X ⊗ I_{D'}   (X ∈ 𝓑(K)).
  Then V is an isometry, W^±V = I, ½(‖W⁺v‖² + ‖W⁻v‖²) ≤ ‖v‖² for v ∈ K^{D'}, the map Φ is a *-homomorphism with
  Φ(I) = I and Φ(X)V = VX, and
     ½ Σ_± (W^±)*p_±(t)W^± = ι₋p₋(t)ι₋* + ι₊p₊(t)ι₊*   for all polynomials p₊ and p₋."

  After it: "In the notation of Definition 3.1, Proposition 4.5 and Lemma 4.6 say that (N1), (N3), the first
  sentence of (N4), and (N5) hold at a level n with (K_n,t_n,e_n) = (K,t,e), (K_{n+1},t_{n+1},e_{n+1}) =
  (K^{D'},S,[e]_0), V_n = V, W_n^± = W^±, Φ_n = Φ, and with τ_{n+1} = τ, μ_{n+1} = μ, and the error 7L(t)τ in (N4)."

Lean (in the namespace `TwoSided.StepParams`).
* `Viso` is `V` as an isometry, `Wp`, `Wm` are `W^±`, `Φ` is `Φ`; that it is a *-homomorphism is its type.
* Lemma 4.6: `Wp_V`, `Wm_V`, `bessel`, `Φ_one`, `Φ_comp_V`, `half_sum_W`; all together `seplevel`.
* The paragraph after it: `sepLevel_fields` has the fields of `SepStep` which do not speak of forms, in the form in
  which `SepStep` has them.
* `toFLevel` is the block `(K^{D'}, S, [e]_0)` with a form β which is balanced for `S`; `sepStep` is the
  structure `SepStep`, given the two estimates for β of Corollary 4.10 (`TwoSided/Step/Exists.lean`).
-/
import TwoSided.Step.NRS
import TwoSided.Step.SepStep

open Polynomial ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

namespace Step

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `(X ⊗ I_n)* = X* ⊗ I_n` -/
theorem adjoint_ampl (n : ℕ) (X : K →L[ℂ] K) : adjoint (ampl n X) = ampl n (adjoint X) := by
  refine ((eq_adjoint_iff _ _).2 fun v w => ?_).symm
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => adjoint_inner_left X (w j) (v j)

/-- **`Φ(X) = X ⊗ I_n`** as a *-homomorphism -/
def amplHom (n : ℕ) : (K →L[ℂ] K) →⋆ₙₐ[ℂ] (Slots K n →L[ℂ] Slots K n) where
  toFun := ampl n
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' X := by rw [star_eq_adjoint, star_eq_adjoint, adjoint_ampl]

theorem amplHom_apply (n : ℕ) (X : K →L[ℂ] K) : amplHom (K := K) n X = ampl n X := rfl

theorem amplHom_one (n : ℕ) : amplHom (K := K) n 1 = 1 := rfl

end Step

namespace StepParams

open Step

theorem sqrt_two_ne_zero : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)

section Lemma46

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ}
  (p : StepParams t e d)

theorem norm_V (b : K) : ‖p.V b‖ = ‖b‖ := by
  have hD := p.four_le_D
  have hD1 : p.D - 1 < p.D' := by have := p.D_le_D'; omega
  have h : ‖bracket (n := p.D') 0 b + bracket (p.D - 1) b‖ ^ 2 = 2 * ‖b‖ ^ 2 := by
    rw [@norm_add_sq ℂ, inner_bracket, slot_bracket_ne (by omega), inner_zero_right, norm_bracket p.D'_pos,
      norm_bracket hD1]
    simp only [map_zero]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), V_apply, norm_smul, mul_pow, h, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt zero_le_two,
    inv_mul_cancel_left₀ two_ne_zero]

/-- **Lemma 4.6**: `V` is an isometry. -/
def Viso : K →ₗᵢ[ℂ] p.Space where
  toLinearMap := (p.V : K →ₗ[ℂ] p.Space)
  norm_map' := p.norm_V

@[simp] theorem Viso_apply (b : K) : p.Viso b = p.V b := rfl

theorem Viso_toContinuousLinearMap : p.Viso.toContinuousLinearMap = p.V := rfl

variable [CompleteSpace K]

/-- `W⁺ = √2 ι₊*` -/
def Wp : p.Space →L[ℂ] K := ((√2 : ℝ) : ℂ) • adjoint p.ιp.toContinuousLinearMap

/-- `W⁻ = √2 ι₋*` -/
def Wm : p.Space →L[ℂ] K := ((√2 : ℝ) : ℂ) • adjoint p.ιm.toContinuousLinearMap

theorem Wp_apply (v : p.Space) : p.Wp v = ((√2 : ℝ) : ℂ) • slot (p.D - 1) v := by
  rw [Wp, adjoint_ιp]; rfl

theorem Wm_apply (v : p.Space) : p.Wm v = ((√2 : ℝ) : ℂ) • slot 0 v := by
  rw [Wm, adjoint_ιm]; rfl

/-- **Lemma 4.6**: `W⁺V = I` -/
theorem Wp_V (b : K) : p.Wp (p.V b) = b := by
  have hD := p.four_le_D
  have hD1 : p.D - 1 < p.D' := by have := p.D_le_D'; omega
  rw [Wp_apply, V_apply, map_smul, map_add, slot_bracket_ne (by omega), slot_bracket_self hD1, zero_add,
    smul_inv_smul₀ sqrt_two_ne_zero]

/-- **Lemma 4.6**: `W⁻V = I` -/
theorem Wm_V (b : K) : p.Wm (p.V b) = b := by
  have hD := p.four_le_D
  rw [Wm_apply, V_apply, map_smul, map_add, slot_bracket_self p.D'_pos, slot_bracket_ne (by omega), add_zero,
    smul_inv_smul₀ sqrt_two_ne_zero]

/-- **Lemma 4.6**: `½ (‖W⁺v‖² + ‖W⁻v‖²) ≤ ‖v‖²` -/
theorem bessel (v : p.Space) : (‖p.Wp v‖ ^ 2 + ‖p.Wm v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2 := by
  have hD := p.four_le_D
  have hD1 : p.D - 1 < p.D' := by have := p.D_le_D'; omega
  have h : ‖slot 0 v‖ ^ 2 + ‖slot (p.D - 1) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum_slot, ← Finset.sum_pair (f := fun j => ‖slot j v‖ ^ 2) (show 0 ≠ p.D - 1 by omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => sq_nonneg _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact Finset.mem_range.2 (by omega)
  rw [Wp_apply, Wm_apply, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  linarith

/-- `Φ(X) = X ⊗ I_{D'}`, a *-homomorphism -/
def Φ : (K →L[ℂ] K) →⋆ₙₐ[ℂ] (p.Space →L[ℂ] p.Space) := amplHom p.D'

theorem Φ_apply (X : K →L[ℂ] K) : p.Φ X = ampl p.D' X := rfl

/-- `Φ(t) = x` -/
theorem Φ_t : p.Φ t = p.x := rfl

/-- **Lemma 4.6**: `Φ(I) = I` -/
theorem Φ_one : p.Φ 1 = 1 := rfl

/-- **Lemma 4.6**: `Φ(X)V = VX` -/
theorem Φ_comp_V (X : K →L[ℂ] K) : p.Φ X ∘L p.V = p.V ∘L X := by
  ext1 b
  rw [comp_apply, comp_apply, Φ_apply, V_apply, V_apply, map_smul, map_add, ampl_bracket, ampl_bracket]

/-- `(W^±)*XW^± = 2 ι_±Xι_±*`, for an isometry `J` in place of `ι_±` -/
theorem adjoint_sqrt_two_smul_comp (J : K →ₗᵢ[ℂ] p.Space) (X : K →L[ℂ] K) :
    adjoint (((√2 : ℝ) : ℂ) • adjoint J.toContinuousLinearMap) ∘L X ∘L
      (((√2 : ℝ) : ℂ) • adjoint J.toContinuousLinearMap) =
    (2 : ℂ) • (J.toContinuousLinearMap ∘L X ∘L adjoint J.toContinuousLinearMap) := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  rw [map_smulₛₗ, adjoint_adjoint, Complex.conj_ofReal]
  ext1 v
  simp only [comp_apply, smul_apply, map_smul, smul_smul, h2]

/-- **Lemma 4.6**, last identity: `½ Σ_± (W^±)*p_±(t)W^± = ι₋p₋(t)ι₋* + ι₊p₊(t)ι₊*` -/
theorem half_sum_W (pp pm : ℂ[X]) :
    (1 / 2 : ℂ) • (adjoint p.Wp ∘L aeval t pp ∘L p.Wp + adjoint p.Wm ∘L aeval t pm ∘L p.Wm) =
      p.ιm.toContinuousLinearMap ∘L aeval t pm ∘L adjoint p.ιm.toContinuousLinearMap +
        p.ιp.toContinuousLinearMap ∘L aeval t pp ∘L adjoint p.ιp.toContinuousLinearMap := by
  rw [Wp, Wm, adjoint_sqrt_two_smul_comp, adjoint_sqrt_two_smul_comp]
  module

/-- **Lemma 4.6** (a separation level). -/
theorem seplevel :
    (∀ b : K, ‖p.V b‖ = ‖b‖) ∧ (∀ b : K, p.Wp (p.V b) = b) ∧ (∀ b : K, p.Wm (p.V b) = b) ∧
    (∀ v : p.Space, (‖p.Wp v‖ ^ 2 + ‖p.Wm v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2) ∧
    p.Φ 1 = 1 ∧ (∀ X : K →L[ℂ] K, p.Φ X ∘L p.V = p.V ∘L X) ∧
    ∀ pp pm : ℂ[X],
      (1 / 2 : ℂ) • (adjoint p.Wp ∘L aeval t pp ∘L p.Wp + adjoint p.Wm ∘L aeval t pm ∘L p.Wm) =
        p.ιm.toContinuousLinearMap ∘L aeval t pm ∘L adjoint p.ιm.toContinuousLinearMap +
          p.ιp.toContinuousLinearMap ∘L aeval t pp ∘L adjoint p.ιp.toContinuousLinearMap :=
  ⟨p.norm_V, p.Wp_V, p.Wm_V, p.bessel, p.Φ_one, p.Φ_comp_V, p.half_sum_W⟩

end Lemma46

/-! ### (N1), (N3), (N4), (N5) -/

section Level

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {t : K →L[ℂ] K} {e : K} {d : ℕ} (p : StepParams t e d) {ε : ℝ}

omit [FiniteDimensional ℂ K] in
/-- `2d ≤ dD'` -/
theorem two_mul_d_le : 2 * d ≤ d * p.D' := by
  rw [mul_comm]
  exact Nat.mul_le_mul_left d (by have := p.four_le_D; have := p.D_le_D'; omega)

/-- **The paragraph after Lemma 4.6**: the fields of `SepStep` which do not speak of forms, for every step with a
tail. -/
theorem sepLevel_fields (hε : 0 < ε) (hΓ : ε * ‖p.Γ‖ ≤ p.τ) : ∃ μ : ℝ, 0 < μ ∧ 2 * d ≤ d * p.D' ∧
    -- (N1)
    (∀ X : K →L[ℂ] K,
      p.Φ X ∘L p.Viso.toContinuousLinearMap = p.Viso.toContinuousLinearMap ∘L X) ∧
    ‖p.S ε - p.Φ t‖ ≤ p.τ ∧ ‖p.S ε‖ ≤ ‖t‖ + p.τ ∧
    -- (N3)
    (∀ v, p.Wp (p.Viso v) = v) ∧ (∀ v, p.Wm (p.Viso v) = v) ∧
    (∀ v, (‖p.Wp v‖ ^ 2 + ‖p.Wm v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2) ∧
    -- (N4), first sentence
    (∀ pp pm : ℂ[X], pp ∈ NTests t d → pm ∈ NTests t d → ∃ g ∈ NTests (p.S ε) (d * p.D'),
      ‖aeval (p.S ε) g - (1 / 2 : ℂ) •
          (adjoint p.Wp ∘L aeval t pp ∘L p.Wp + adjoint p.Wm ∘L aeval t pm ∘L p.Wm)‖ ≤
        7 * Lconst t d * p.τ) ∧
    -- (N5)
    ∀ v w : p.Space, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖p.Wm v‖ → 1 / 2 ≤ ‖p.Wp w‖ →
      ∃ g ∈ NTests (p.S ε) (d * p.D'), μ ≤ (⟪w, aeval (p.S ε) g v⟫_ℂ).re := by
  obtain ⟨μ, h0, h⟩ := p.reach hε
  refine ⟨μ, h0, p.two_mul_d_le, p.Φ_comp_V, p.norm_S_sub_x_le hε hΓ, p.norm_S_le hε hΓ, p.Wp_V, p.Wm_V,
    p.bessel, fun pp pm hpp hpm => ?_, h⟩
  rw [half_sum_W]
  exact p.split hε hΓ hpm hpp

end Level

/-! ### The structure `SepStep` -/

section Packaging

variable {A : FLevel} (p : StepParams A.t A.e A.d) {ε : ℝ}

/-- The block `(K^{D'}, S, [e]_0)` with a form `β` which is balanced for `S`. -/
def toFLevel (hε : 0 < ε) (β : p.Space →ₗ[ℂ] p.Space →ₗ[ℂ] ℂ) (hβ : IsBalanced β (p.S ε)) : FLevel where
  K := p.Space
  d := A.d * p.D'
  t := p.S ε
  e := bracket 0 A.e
  isBlock := p.isBlock_S hε
  e_norm := p.norm_bracket_e
  β := β
  bal := hβ

/-- **A step with a tail is a separation level**: the structure `SepStep` for the step and a form `β` which is
balanced for `S` and satisfies the two estimates of Corollary 4.10. -/
theorem sepStep (hε : 0 < ε) (hΓ : ε * ‖p.Γ‖ ≤ p.τ) {β : p.Space →ₗ[ℂ] p.Space →ₗ[ℂ] ℂ}
    (hβ : IsBalanced β (p.S ε)) {δ : ℝ} (hnorm : formNorm β ≤ (1 + δ) * formNorm A.β)
    (hcompat : ∀ a b : A.K, ‖β (p.V a) (p.V b) - A.β a b‖ ≤ δ * formNorm A.β * ‖a‖ * ‖b‖) :
    Nonempty (SepStep A (p.toFLevel hε β hβ) p.τ δ) := by
  obtain ⟨μ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := p.sepLevel_fields hε hΓ
  exact ⟨{ V := p.Viso, Φ := p.Φ, Wp := p.Wp, Wm := p.Wm, μ := μ, μ_pos := h0, dim := h1, inter := h2,
           near := h3, norm_le := h4, N3_Wp := h5, N3_Wm := h6, N3_bessel := h7, N4 := h8, N5 := h9,
           form_norm := hnorm, form_compat := hcompat }⟩

end Packaging

end StepParams

end TwoSided
