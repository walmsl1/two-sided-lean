/-
TwoSided/Conv/ExpNil.lean — the model is replaced by a nilpotent operator, together with its form.

Paper labels: `prop:expnil` (Proposition 5.5), `eq:approx` (5.4), `eq:3gamma0` (5.5), `lem:lognil` (Lemma 5.4),
`one:prop:convform` (Proposition 5.9), `lem:formnorm` (Lemma 2.5), `eq:exp` (3.2).

  Proposition 5.5. "Let S_0 be an operator on a Hilbert space E_0 of dimension d which is diagonalizable with d
  distinct eigenvalues ζ_1,…,ζ_d, and let ρ_0 ≥ max_k |ζ_k|. Let σ ∈ {1,−1}, let c ≥ 1 be a real number, and let
  δ,γ ∈ (0,1]. Then there are a finite-dimensional Hilbert space G°, an operator Y on G°, and a nilpotent operator Q
  on E_0 ⊕ G° such that
  (i) ‖Q − S_0 ⊕ Y‖ ≤ γ;
  (ii) ‖Y‖ ≤ ρ_0, and ‖e^{σcY}‖ ≤ e^δ max_k max{1, |e^{σcζ_k}|} + γ;
  (iii) for every bilinear form β̂ on E_0 which is balanced for S_0 there is a bilinear form β° on G° such that
        β̂ ⊕ β° is balanced for Q and ‖β̂ ⊕ β°‖ ≤ ‖β̂‖."

  From the proof. "Put a = max{1, 2cρ_0/δ}, γ_0 = γ/(3 max{cond(Z), c e^{c(ρ_0+1)}}), and then choose an integer
  N ≥ 2 with ρ_0 e^a N^{−1/2} ≤ γ_0. […]
     ‖N_ky_k − ζ_ky_k‖ = ‖N_k*y_k − ζ̄_ky_k‖ ≤ γ_0,   ‖N_k‖ ≤ ρ_0.                                          (5.4)
  […] ‖N_k − (ζ_k ⊕ Y_k)‖ ≤ 3γ_0."                                                                       (5.5)

The operators `N_ζ` of Lemma 5.4 enter as a hypothesis. The orthogonal sums, the compressions to
`y^⊥`, and the similarity `Z̃ = Z ⊕ I` (`glueTo`, `glueFrom`) are those of the first paper's project,
`InvSubset/IH/Nilpotent/Replace.lean`; the proof follows its theorem `exists_nilpotent_replacement`.

Lean names.
* `norm_exp_compr_le`: `‖e^{sY_k}‖ ≤ ‖e^{s(ζ_k ⊕ Y_k)}‖`.
* `exists_nat_mul_inv_sqrt_le`: the choice of `N`.
* `norm_exp_smul_sub_le`: the comparison of `e^{sN_k}` and `e^{s(ζ_k ⊕ Y_k)}`, by (3.2).
* `exists_exp_nilpotent_replacement`: Proposition 5.5, from `LogNilSpec`.
-/
import TwoSided.Basic.Exp
import TwoSided.Basic.Estimates
import TwoSided.Conv.LogNilSpec

open Polynomial ContinuousLinearMap NormedSpace

noncomputable section

namespace TwoSided

open InvSubset

/-- `‖e^{sY}‖ ≤ ‖e^{s(l ⊕ Y)}‖` for the compression `Y` of `T` to `y^⊥`, because `e^{s(l ⊕ Y)} = e^{sl} ⊕ e^{sY}`. -/
theorem norm_exp_compr_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (y : H) (l : ℂ) (T : H →L[ℂ] H) (s : ℂ) :
    ‖exp (s • compr y T)‖ ≤ ‖exp (s • cutOp y l T)‖ := by
  have h : (perp y).subtypeL ∘L compr y T = cutOp y l T ∘L (perp y).subtypeL := by
    ext g
    change ((compr y T g : perp y) : H) = cutOp y l T (g : H)
    rw [cutOp_apply, inner_perp, mul_zero, zero_smul, zero_add, perpProj_coe]
  refine opNorm_le_bound _ (norm_nonneg _) fun g => ?_
  have h1 : ((exp (s • compr y T) g : perp y) : H) = exp (s • cutOp y l T) (g : H) :=
    apply_exp_eq (comp_smul_eq h s) g
  rw [← Submodule.norm_coe, h1]
  exact le_opNorm _ _

/-- There is an integer `N ≥ 2` with `M N^{-1/2} ≤ g`. -/
theorem exists_nat_mul_inv_sqrt_le (M : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ N : ℕ, 2 ≤ N ∧ M * (√N)⁻¹ ≤ g := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((M / g) ^ 2)
  refine ⟨max n 2, le_max_right _ _, ?_⟩
  have h1 : M / g ≤ √(max n 2 : ℕ) :=
    Real.le_sqrt_of_sq_le (hn.trans (by exact_mod_cast le_max_left _ _))
  have h2 : 0 < √(max n 2 : ℕ) := Real.sqrt_pos.2 (by positivity)
  rw [← div_eq_mul_inv, div_le_iff₀ h2]
  rwa [div_le_iff₀ hg, mul_comm] at h1

/-- By (3.2): if `‖s‖ = c`, `‖T‖ ≤ R`, `‖T − D‖ ≤ r ≤ 1`, then `‖e^{sT} − e^{sD}‖ ≤ r c e^{c(R+1)}`. -/
theorem norm_exp_smul_sub_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {T D : H →L[ℂ] H} {s : ℂ} {c R r : ℝ} (hs : ‖s‖ = c) (hT : ‖T‖ ≤ R)
    (hTD : ‖T - D‖ ≤ r) (hr : r ≤ 1) :
    ‖exp (s • T) - exp (s • D)‖ ≤ r * (c * Real.exp (c * (R + 1))) := by
  have hc : 0 ≤ c := hs ▸ norm_nonneg s
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hTD
  have h := norm_exp_sub_exp_le (s • T) (s • D)
  rw [← smul_sub, norm_smul, norm_smul, hs] at h
  calc _ ≤ c * ‖T - D‖ * Real.exp (c * ‖T‖ + c * ‖T - D‖) := h
    _ ≤ c * r * Real.exp (c * (R + 1)) := by
        gcongr
        rw [← mul_add]
        gcongr
        exact hTD.trans hr
    _ = _ := by ring

/-- **Proposition 5.5** (`prop:expnil`). `S₀` has the `L = dim E₀ ≥ 1` distinct eigenvalues `ζ_k` with the unit
eigenvectors `w_k`; `max_k` is `⨆ k`. -/
theorem exists_exp_nilpotent_replacement (hN : LogNilSpec) {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀] {L : ℕ} (hL : Module.finrank ℂ E₀ = L)
    (hL0 : 0 < L) {S₀ : E₀ →L[ℂ] E₀} {ζ : Fin L → ℂ} {w : Fin L → E₀}
    (hζ : Function.Injective ζ) (hw1 : ∀ k, ‖w k‖ = 1) (hw : ∀ k, S₀ (w k) = ζ k • w k)
    {ρ₀ : ℝ} (hρ : ∀ k, ‖ζ k‖ ≤ ρ₀) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {c : ℝ} (hc : 1 ≤ c)
    {δ γ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G)
      (_ : FiniteDimensional ℂ G) (Y : G →L[ℂ] G)
      (Q : WithLp 2 (E₀ × G) →L[ℂ] WithLp 2 (E₀ × G)),
      IsNilpotent Q ∧
      -- (i)
      ‖Q - sumOp S₀ Y‖ ≤ γ ∧
      -- (ii)
      ‖Y‖ ≤ ρ₀ ∧
      ‖exp (((σ : ℂ) * (c : ℂ)) • Y)‖ ≤
        Real.exp δ * (⨆ k, max 1 ‖Complex.exp ((σ : ℂ) * (c : ℂ) * ζ k)‖) + γ ∧
      -- (iii)
      ∀ β : E₀ →ₗ[ℂ] E₀ →ₗ[ℂ] ℂ, IsBalanced β S₀ →
        ∃ βG : G →ₗ[ℂ] G →ₗ[ℂ] ℂ,
          IsBalanced (sumForm β βG) Q ∧ formNorm (sumForm β βG) ≤ formNorm β := by
  have k₀ : Fin L := ⟨0, hL0⟩
  have hc0 : 0 < c := by linarith
  have hρ0 : 0 ≤ ρ₀ := (norm_nonneg _).trans (hρ k₀)
  have hwne (k) : w k ≠ 0 := by rw [← norm_ne_zero_iff, hw1]; exact one_ne_zero
  -- the map `Z`
  obtain ⟨Z, hZ⟩ := exists_eigenEquiv hL hζ hwne hw
  set A : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀ :=
    (Z : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀) with hAdef
  set B : E₀ →L[ℂ] EuclideanSpace ℂ (Fin L) :=
    (Z.symm : E₀ →L[ℂ] EuclideanSpace ℂ (Fin L)) with hBdef
  have hA (k) : A (EuclideanSpace.single k 1) = w k := hZ k
  have hAS (k) : S₀ (A (EuclideanSpace.single k 1)) = ζ k • A (EuclideanSpace.single k 1) := by
    rw [hA, hw]
  have hA1 : 1 ≤ ‖A‖ := by
    have := A.le_opNorm (EuclideanSpace.single k₀ 1)
    rw [hA, hw1] at this
    simpa using this
  have hB1 : 1 ≤ ‖B‖ := by
    have h1 := B.le_opNorm (w k₀)
    have h2 : B (w k₀) = EuclideanSpace.single k₀ 1 := by
      rw [← hZ k₀]; exact Z.symm_apply_apply _
    rw [h2, hw1] at h1
    simpa using h1
  -- the constants `a`, `γ₀`, `N`
  set a : ℝ := max 1 (2 * c * ρ₀ / δ) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha0 : 0 < a := by linarith
  set m := max (‖A‖ * ‖B‖) (c * Real.exp (c * (ρ₀ + 1))) with hm
  have hm1 : 1 ≤ m := (one_le_mul_of_one_le_of_one_le hA1 hB1).trans (le_max_left _ _)
  have hm0 : 0 < m := by linarith
  set g₀ := γ / (3 * m) with hg₀
  have hg₀0 : 0 < g₀ := by positivity
  have hg₀m : 3 * g₀ * m = γ := by rw [hg₀]; field_simp
  have hg₀1 : 3 * g₀ ≤ 1 := by nlinarith
  obtain ⟨N, hN2, hNg⟩ := exists_nat_mul_inv_sqrt_le (ρ₀ * Real.exp a) hg₀0
  -- the operators `N_k` and the vectors `y_k`, with (5.4)
  choose T y hTN hTbal hTn hTexp hy hCy hTy hTy' using fun k => hN a ha1 N (by omega) (ζ k)
  have hsmall (k) : ‖ζ k‖ / a * Real.exp a * (√N)⁻¹ ≤ g₀ := by
    refine le_trans ?_ hNg
    gcongr
    exact (div_le_self (norm_nonneg _) ha1).trans (hρ k)
  have hTρ (k) : ‖T k‖ ≤ ρ₀ := (hTn k).trans (hρ k)
  -- (5.5)
  set D := fun k => cutOp (y k) (ζ k) (T k) with hD
  have hTD (k) : ‖T k - D k‖ ≤ 3 * g₀ :=
    (norm_sub_cutOp_le (hy k) ((hTy k).trans (hsmall k)) ((hTy' k).trans (hsmall k))).trans
      (by linarith)
  -- `Q = Z̃ Ñ Z̃⁻¹`
  set Nt := piOp T with hNt
  set Q := glueTo y A ∘L Nt ∘L glueFrom y B with hQ
  have hinv (x) : glueFrom y B (glueTo y A x) = x := glueFrom_glueTo hy Z x
  have hinv' (z) : glueTo y A (glueFrom y B z) = z := glueTo_glueFrom hy Z z
  have hQZ : glueTo y A ∘L Nt = Q ∘L glueTo y A := by
    ext1 x; simp only [hQ, comp_apply, hinv]
  refine ⟨Gcirc y, inferInstance, inferInstance, inferInstance,
    piOp fun k => compr (y k) (T k), Q, ⟨N, ?_⟩, ?_, ?_, ?_, fun β hβ => ?_⟩
  · -- `Q^N = 0`
    ext1 z
    have h0 : (Nt ^ N) (glueFrom y B z) = 0 := by
      refine PiLp.ext fun k => ?_
      rw [hNt, piOp_pow_apply, hTN]; rfl
    have h1 : (Q ^ N) (glueTo y A (glueFrom y B z)) = glueTo y A ((Nt ^ N) (glueFrom y B z)) :=
      (congrArg (fun S : _ →L[ℂ] _ => S (glueFrom y B z)) (comp_pow_eq hQZ N)).symm
    rw [hinv', h0, map_zero] at h1
    exact h1
  · -- (i)
    have hdiff : Q - sumOp S₀ (piOp fun k => compr (y k) (T k)) =
        glueTo y A ∘L (Nt - piOp D) ∘L glueFrom y B := by
      ext1 z
      have h := glueTo_piOp_cutOp hy hAS T (glueFrom y B z)
      rw [hinv'] at h
      simp only [sub_apply, comp_apply, map_sub, hQ]
      rw [← h]
    have hND : ‖Nt - piOp D‖ ≤ 3 * g₀ :=
      norm_le_of_piOp (T := fun k => T k - D k) (by positivity) (fun x k => rfl) hTD
    rw [hdiff]
    calc _ ≤ ‖A‖ * (3 * g₀ * ‖B‖) := by
          refine (opNorm_comp_le _ _).trans (mul_le_mul (norm_glueTo_le hy le_rfl hA1) ?_
            (norm_nonneg _) (norm_nonneg _))
          exact (opNorm_comp_le _ _).trans (mul_le_mul hND (norm_glueFrom_le hy le_rfl hB1)
            (norm_nonneg _) (by positivity))
      _ = 3 * g₀ * (‖A‖ * ‖B‖) := by ring
      _ ≤ 3 * g₀ * m := by gcongr; exact le_max_left _ _
      _ = γ := hg₀m
  · -- (ii), first estimate
    exact norm_le_of_piOp (T := fun k => compr (y k) (T k)) hρ0 (fun x k => rfl)
      fun k => (norm_compr_le _ _).trans (hTρ k)
  · -- (ii), second estimate
    set s : ℂ := (σ : ℂ) * (c : ℂ) with hs
    have hsr : s = (((σ : ℝ) * c : ℝ) : ℂ) := by rw [hs]; push_cast; rfl
    have hsn : ‖s‖ = c := by
      rw [hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      rcases hσ with rfl | rfl <;> simp
    have hbdd : BddAbove (Set.range fun k => max 1 ‖Complex.exp (s * ζ k)‖) :=
      (Set.finite_range _).bddAbove
    have hsup : 0 ≤ ⨆ k, max 1 ‖Complex.exp (s * ζ k)‖ :=
      Real.iSup_nonneg fun _ => by positivity
    rw [smul_piOp, exp_piOp]
    refine norm_le_of_piOp (T := fun k => exp (s • compr (y k) (T k))) (by positivity)
      (fun x k => rfl) fun k => ?_
    have h1 : ‖exp (s • T k)‖ ≤ Real.exp δ * max 1 ‖Complex.exp (s * ζ k)‖ := by
      have h := hTexp k ((σ : ℝ) * c)
      rw [← hsr] at h
      refine h.trans ?_
      have h3 : 2 * ‖s * ζ k‖ / a ≤ δ := by
        rw [norm_mul, hsn, div_le_iff₀ ha0]
        have h4 : 2 * c * ρ₀ ≤ a * δ := (div_le_iff₀ hδ0).1 (le_max_right _ _)
        have h5 : c * ‖ζ k‖ ≤ c * ρ₀ := mul_le_mul_of_nonneg_left (hρ k) hc0.le
        linarith
      have h6 : Real.exp (max 0 (s * ζ k).re) = max 1 ‖Complex.exp (s * ζ k)‖ := by
        rw [Real.exp_monotone.map_max, Real.exp_zero, Complex.norm_exp]
      rw [← h6, ← Real.exp_add, Real.exp_le_exp]
      linarith
    have h2 : ‖exp (s • T k) - exp (s • D k)‖ ≤ γ := by
      refine (norm_exp_smul_sub_le hsn (hTρ k) (hTD k) hg₀1).trans ?_
      rw [← hg₀m]
      gcongr
      exact le_max_right _ _
    calc _ ≤ ‖exp (s • D k)‖ := norm_exp_compr_le _ _ _ _
      _ ≤ ‖exp (s • T k)‖ + ‖exp (s • T k) - exp (s • D k)‖ := norm_le_norm_add_norm_sub _ _
      _ ≤ _ := by
          refine add_le_add (h1.trans ?_) h2
          gcongr
          exact le_ciSup hbdd k
  · -- (iii)
    have hvv (k l : Fin L) (hkl : k ≠ l) : β (w k) (w l) = 0 :=
      form_eigenvectors_eq_zero hβ hζ hw hkl
    refine ⟨betaCirc y fun k => β (w k) (w k), fun z z' => ?_, ?_⟩
    · rw [← hinv' z, ← hinv' z']
      have hQ1 (x) : Q (glueTo y A x) = glueTo y A (Nt x) :=
        (congrArg (fun S : _ →L[ℂ] _ => S x) hQZ).symm
      rw [hQ1, hQ1, sumForm_glueTo hy hCy hvv hA, sumForm_glueTo hy hCy hvv hA]
      exact Finset.sum_congr rfl fun k _ => congrArg _ (hTbal k _ _)
    · rw [formNorm_sumForm]
      refine max_le le_rfl (formNorm_betaCirc_le y (formNorm_nonneg β) fun k => ?_)
      simpa [hw1] using norm_apply_le_formNorm β (w k) (w k)

end TwoSided
