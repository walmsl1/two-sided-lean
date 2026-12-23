/-
TwoSided/Conv/Level.lean — an exponential conversion step as a level of a tower of norm type.

Paper labels: `lem:convlevel` (Lemma 5.7), `def:expconv` (Definition 5.1), `def:normtower` (Definition 3.1),
`eq:tests` (2.1), `eq:Lt` (2.2), `eq:testlip` (3.3), `sec:conversion` (Section 5).

  Lemma 5.7 (a conversion level). "Let (K,t,e) be a block with ‖t‖ ≤ 1, and let (E,S,v), J, and c be an
  exponential conversion step for (K,t,e) with tolerance η and any target and sign, with ‖S‖ ≤ 1. Let V = J,
  W⁺ = W⁻ = J*, and Φ(X) = JXJ* for X ∈ 𝓑(K). Then W^±V = I, ½ Σ_± ‖W^±x‖² ≤ ‖x‖² for x ∈ E, the map Φ is a
  *-homomorphism with Φ(X)V = VX, ‖S − Φ(t)‖ ≤ η, and for all p₊,p₋ ∈ 𝒯(K,t) there is g ∈ 𝒯(E,S) with
     ‖g(S) − ½ Σ_± (W^±)*p_±(t)W^±‖ ≤ 2 L(t) η."

Lean names.
* `Φ` is `conjHom J` of `TwoSided/Basic/Exp.lean`; that it is a *-homomorphism is its type.
* `convlevel_test`: the last assertion, in the form of the field `N4` of `ConvStep`.
* `convlevel`: all assertions, in the form of the fields (N1), (N3), (N4) of `NTower`.

Of the step only (X1) is used: no target, no sign, no exponent, and neither (X2) nor (X3). So the hypothesis is (X1),
which is the field `X1` of `HoldsX`.
-/
import TwoSided.Basic.Exp
import TwoSided.Basic.Estimates
import InvSubset.IH.Tower.ConvLevel

open Polynomial ContinuousLinearMap

noncomputable section

namespace TwoSided

open InvSubset

variable {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {t : K →L[ℂ] K} {e : K} {d : ℕ} {S : E →L[ℂ] E} {v : E} {d' : ℕ} {η : ℝ}

omit [FiniteDimensional ℂ K] [CompleteSpace K] in
/-- The normalization `g = p / max{1, ‖p(S)‖}`: if `p(S)` is within `r` of an operator of norm at most `1`, then `g`
is a test and `‖g(S) − p(S)‖ ≤ r`. -/
theorem exists_mem_NTests_of_near {p : ℂ[X]} (hp : X ^ 2 ∣ p) (hdeg : p.natDegree < d')
    {Y : E →L[ℂ] E} (hY : ‖Y‖ ≤ 1) {r : ℝ} (hr : ‖aeval S p - Y‖ ≤ r) :
    ∃ g ∈ NTests S d', ‖aeval S g - aeval S p‖ ≤ r := by
  set m : ℝ := max 1 ‖aeval S p‖ with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := by linarith
  have hmi : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  refine ⟨((m⁻¹ : ℝ) : ℂ) • p, ⟨dvd_smul_of_dvd _ hp, (natDegree_smul_le _ _).trans_lt hdeg, ?_⟩, ?_⟩
  · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hm0).le,
      inv_mul_le_iff₀ hm0, mul_one]
    exact le_max_right _ _
  · have h1 : aeval S (((m⁻¹ : ℝ) : ℂ) • p) - aeval S p = ((m⁻¹ - 1 : ℝ) : ℂ) • aeval S p := by
      rw [map_smul]; push_cast; rw [sub_smul, one_smul]
    rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    have h2 := norm_le_norm_add_norm_sub' (aeval S p) Y
    have h3 : m ≤ 1 + r := max_le (by linarith [(norm_nonneg _).trans hr]) (by linarith)
    have h4 : (1 - m⁻¹) * ‖aeval S p‖ ≤ (1 - m⁻¹) * m :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    have h5 : (1 - m⁻¹) * m = m - 1 := by field_simp
    linarith

/-- **Lemma 5.7, the tests**: for `p₊, p₋ ∈ 𝒯(K,t)` there is `g ∈ 𝒯(E,S)` with
`‖g(S) − ½ (Jp₊(t)J* + Jp₋(t)J*)‖ ≤ 2 L(t) η`. This is the field `N4` of `ConvStep`; `hX` is (X1). -/
theorem convlevel_test (hK : IsBlock t e d) (hE : IsBlock S v d') (J : K →ₗᵢ[ℂ] E) (ht : ‖t‖ ≤ 1)
    (hS : ‖S‖ ≤ 1)
    (hX : ‖S - J.toContinuousLinearMap ∘L t ∘L adjoint J.toContinuousLinearMap‖ ≤ η)
    {pp pm : ℂ[X]} (hpp : pp ∈ NTests t d) (hpm : pm ∈ NTests t d) :
    ∃ g ∈ NTests S d', ‖aeval S g - (1 / 2 : ℂ) •
        (J.toContinuousLinearMap ∘L aeval t pp ∘L adjoint J.toContinuousLinearMap +
          J.toContinuousLinearMap ∘L aeval t pm ∘L adjoint J.toContinuousLinearMap)‖ ≤
      2 * Lconst t d * η := by
  -- `p = (p₊ + p₋)/2` is a test, and the average is `Jp(t)J* = p(JtJ*)`
  set p : ℂ[X] := (1 / 2 : ℂ) • (pp + pm) with hp
  have hpt : p ∈ NTests t d := half_smul_add_mem_NTests hpp hpm
  have havg : (1 / 2 : ℂ) •
      (J.toContinuousLinearMap ∘L aeval t pp ∘L adjoint J.toContinuousLinearMap +
        J.toContinuousLinearMap ∘L aeval t pm ∘L adjoint J.toContinuousLinearMap) =
      conjHom J (aeval t p) := by
    rw [hp, map_smul, map_smul, map_add, map_add]; rfl
  have hp0 : p.coeff 0 = 0 := X_pow_dvd_iff.1 hpt.1 0 (by norm_num)
  have h1 : ‖aeval S p - conjHom J (aeval t p)‖ ≤ Lconst t d * η := by
    rw [← aeval_conjHom J hp0]
    exact (norm_aeval_sub_aeval_le_Lconst hK hpt hS ((norm_conjHom_le J t).trans ht)).trans
      (mul_le_mul_of_nonneg_left hX (Lconst_pos t d).le)
  obtain ⟨g, hg, h2⟩ := exists_mem_NTests_of_near hpt.1
    (hpt.2.1.trans_le (HoldsL.dim_le hK hE J)) ((norm_conjHom_le J _).trans hpt.2.2) h1
  refine ⟨g, hg, ?_⟩
  rw [havg]
  linarith [norm_sub_le_norm_sub_add_norm_sub (aeval S g) (aeval S p) (conjHom J (aeval t p))]

/-- **Lemma 5.7** (`lem:convlevel`), a conversion level, with `V = J`, `W⁺ = W⁻ = J*`, `Φ = conjHom J`. `hX` is
(X1). -/
theorem convlevel (hK : IsBlock t e d) (hE : IsBlock S v d') (J : K →ₗᵢ[ℂ] E) (ht : ‖t‖ ≤ 1)
    (hS : ‖S‖ ≤ 1)
    (hX : ‖S - J.toContinuousLinearMap ∘L t ∘L adjoint J.toContinuousLinearMap‖ ≤ η) :
    -- (N1)
    (∀ X : K →L[ℂ] K,
      conjHom J X ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L X) ∧
    ‖S - conjHom J t‖ ≤ η ∧
    -- (N3)
    (∀ x : K, adjoint J.toContinuousLinearMap (J x) = x) ∧
    (∀ x : E, (‖adjoint J.toContinuousLinearMap x‖ ^ 2 +
      ‖adjoint J.toContinuousLinearMap x‖ ^ 2) / 2 ≤ ‖x‖ ^ 2) ∧
    -- (N4), first sentence
    ∀ pp pm : ℂ[X], pp ∈ NTests t d → pm ∈ NTests t d → ∃ g ∈ NTests S d',
      ‖aeval S g - (1 / 2 : ℂ) •
          (adjoint (adjoint J.toContinuousLinearMap) ∘L aeval t pp ∘L
              adjoint J.toContinuousLinearMap +
            adjoint (adjoint J.toContinuousLinearMap) ∘L aeval t pm ∘L
              adjoint J.toContinuousLinearMap)‖ ≤ 2 * Lconst t d * η := by
  refine ⟨conjHom_comp J, hX, adjoint_apply_self_of_isometry J, fun x => ?_, fun pp pm hpp hpm => ?_⟩
  · have := pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_apply_le J x) 2
    linarith
  · rw [adjoint_adjoint]
    exact convlevel_test hK hE J ht hS hX hpp hpm

end TwoSided
