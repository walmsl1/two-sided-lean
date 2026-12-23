/-
TwoSided/Basic/Exp.lean — the exponential of an operator, and the *-homomorphism of an isometry.

Paper labels: `def:balanced` (Definition 2.1), `subsec:tower` (Section 3.2), `lem:convlevel` (Lemma 5.7),
`sec:forms` (Section 2), `thm:main` (Theorem 1.1).

  Section 2. "For an entire function h(z) = Σ_k h_kz^k and an operator T on a Banach space, h(T) = Σ_k h_kT^k."
  After Definition 2.1: "If X is a Banach space and β is balanced for T, then β is also balanced for h(T) for
  every entire function h, because h(T) is a limit in norm of polynomials in T and β is bounded."
                                                                                       (`IsBalanced.exp`)
  Section 3.2. "The examples which we shall use are … X ↦ JXJ* with an isometry J : K → K' (Lemma 5.7)."
                                                                                              (`conjHom`)
  Proof of Lemma 5.7. "Since J*J = I, the map Φ is linear, multiplicative, and *-preserving, Φ(X)J = JX, and
  ‖J*x‖ ≤ ‖x‖." (`conjHom`, `conjHom_comp`, `adjoint_comp_self_of_isometry`, `norm_adjoint_apply_le`)

For Theorem 1.1 the entire functions that occur are the polynomials and `z ↦ e^{sz}`, so only `NormedSpace.exp` is
treated. What replaces the functional calculus is one lemma, `comp_exp_eq`: if `DA = BD`, then `De^A = e^BD`. From
it: the exponential of an orthogonal sum (`exp_sumOp`, `exp_piOp`), of a restriction (`subtypeL_comp_exp_restrict`,
`exp_restrict_eq`, `adjoint_exp_restrict`), of a similar operator (`exp_conj`), and of `JAJ*` (`exp_conjHom`).
-/
import TwoSided.Common
import InvSubset.Dynamics.Criterion
import InvSubset.IH.Nilpotent.Replace

open Polynomial ContinuousLinearMap NormedSpace
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

/-! ### If `DA = BD`, then `De^A = e^BD` -/

section Banach

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

theorem comp_pow_eq {A : E →L[ℂ] E} {B : F →L[ℂ] F} {D : E →L[ℂ] F} (h : D ∘L A = B ∘L D) (n : ℕ) :
    D ∘L (A ^ n) = (B ^ n) ∘L D := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_def, mul_def, ← ContinuousLinearMap.comp_assoc, ih,
      ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc]

/-- `e^A = Σ_k A^k/k!`. -/
theorem hasSum_exp [CompleteSpace E] (A : E →L[ℂ] E) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) (exp A) :=
  exp_series_hasSum_exp' (𝕂 := ℂ) A

/-- **If `DA = BD`, then `De^A = e^BD`.** `D` need not be invertible, and `A` and `B` may act on different
spaces. -/
theorem comp_exp_eq [CompleteSpace E] [CompleteSpace F] {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    {D : E →L[ℂ] F} (h : D ∘L A = B ∘L D) : D ∘L exp A = exp B ∘L D := by
  have h1 := (hasSum_exp A).mapL (compL ℂ E E F D)
  have h2 := (hasSum_exp B).mapL ((compL ℂ E F F).flip D)
  refine h1.unique (h2.congr_fun fun n => ?_)
  change D ∘L (_ • A ^ n) = (_ • B ^ n) ∘L D
  rw [comp_smul, ContinuousLinearMap.smul_comp, comp_pow_eq h]

theorem apply_exp_eq [CompleteSpace E] [CompleteSpace F] {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    {D : E →L[ℂ] F} (h : D ∘L A = B ∘L D) (x : E) : D (exp A x) = exp B (D x) :=
  congrArg (fun T : E →L[ℂ] F => T x) (comp_exp_eq h)

theorem comp_smul_eq {A : E →L[ℂ] E} {B : F →L[ℂ] F} {D : E →L[ℂ] F} (h : D ∘L A = B ∘L D) (s : ℂ) :
    D ∘L (s • A) = (s • B) ∘L D := by
  rw [comp_smul, ContinuousLinearMap.smul_comp, h]

/-- The exponential of a similar operator: `e^{ZAZ⁻¹} = Ze^AZ⁻¹`. -/
theorem exp_conj [CompleteSpace E] [CompleteSpace F] (Z : E ≃L[ℂ] F) (A : E →L[ℂ] E) :
    exp ((Z : E →L[ℂ] F) ∘L A ∘L (Z.symm : F →L[ℂ] E)) =
      (Z : E →L[ℂ] F) ∘L exp A ∘L (Z.symm : F →L[ℂ] E) := by
  have h : (Z : E →L[ℂ] F) ∘L A =
      ((Z : E →L[ℂ] F) ∘L A ∘L (Z.symm : F →L[ℂ] E)) ∘L (Z : E →L[ℂ] F) := by
    ext x; simp
  have h1 := comp_exp_eq h
  ext x
  have h2 := congrArg (fun T : E →L[ℂ] F => T (Z.symm x)) h1
  simpa using h2.symm

/-- `(e^{sA})^c = e^{scA}`. -/
theorem exp_smul_pow [CompleteSpace E] (A : E →L[ℂ] E) (s : ℂ) (c : ℕ) :
    exp (s • A) ^ c = exp ((s * c) • A) := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]

/-- `(e^{σA})^c = e^{σcA}` for a sign `σ`, in the form in which (X2), (X3) and (N6) have the exponent. -/
theorem exp_sign_smul_pow [CompleteSpace E] (A : E →L[ℂ] E) (σ : ℤ) (c : ℕ) :
    exp ((σ : ℂ) • A) ^ c = exp (((σ * c : ℤ) : ℂ) • A) := by
  rw [exp_smul_pow]; push_cast; rfl

theorem exp_mul_exp_neg [CompleteSpace E] (A : E →L[ℂ] E) : exp A * exp (-A) = 1 := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [← exp_add_of_commute (Commute.refl A).neg_right, add_neg_cancel, exp_zero]

theorem exp_neg_mul_exp [CompleteSpace E] (A : E →L[ℂ] E) : exp (-A) * exp A = 1 := by
  simpa using exp_mul_exp_neg (-A)

/-- **A bounded form which is balanced for `A` is balanced for `e^A`** (after Definition 2.1). -/
theorem _root_.InvSubset.IsBalanced.exp [CompleteSpace E] {β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ} {A : E →L[ℂ] E}
    (hA : IsBalanced β A) (hβ : ∃ C : ℝ, ∀ x y, ‖β x y‖ ≤ C * ‖x‖ * ‖y‖) :
    IsBalanced β (NormedSpace.exp A) := by
  obtain ⟨C, hC⟩ := hβ
  intro x y
  have hs (z : E) : HasSum (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • A ^ n) z) (NormedSpace.exp A z) :=
    (hasSum_exp A).mapL (ContinuousLinearMap.apply ℂ E z)
  -- the two continuous functionals `β(·, y)` and `β(x, ·)`
  have h1 := (hs x).mapL ((β.flip y).mkContinuous (C * ‖y‖) fun z => by
    rw [LinearMap.flip_apply]; exact (hC z y).trans_eq (by ring))
  have h2 := (hs y).mapL ((β x).mkContinuous (C * ‖x‖) fun z => hC x z)
  refine h1.unique (h2.congr_fun fun n => ?_)
  have hn : β ((A ^ n) x) y = β x ((A ^ n) y) := by
    have := InvSubset.IsBalanced.iterate hA n x y
    rwa [iterate_eq_pow] at this
  change β ((((n.factorial : ℂ)⁻¹) • A ^ n) x) y = β x ((((n.factorial : ℂ)⁻¹) • A ^ n) y)
  rw [_root_.smul_apply, _root_.smul_apply, map_smul, map_smul,
    LinearMap.smul_apply, hn]

theorem _root_.InvSubset.IsBalanced.neg {β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ} {A : E →L[ℂ] E}
    (hA : IsBalanced β A) : IsBalanced β (-A) := fun x y => by simp [hA x y]

end Banach

/-! ### Orthogonal sums and adjoints -/

section Sums

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `(e^A)* = e^{A*}`. -/
theorem adjoint_exp (A : E →L[ℂ] E) : adjoint (exp A) = exp (adjoint A) := star_exp A

/-- `e^{A⊕B} = e^A ⊕ e^B`. -/
theorem exp_sumOp (A : E →L[ℂ] E) (B : F →L[ℂ] F) : exp (sumOp A B) = sumOp (exp A) (exp B) := by
  have h1 := comp_exp_eq (A := sumOp A B) (B := A) (D := WithLp.fstL 2 ℂ E F) rfl
  have h2 := comp_exp_eq (A := sumOp A B) (B := B) (D := WithLp.sndL 2 ℂ E F) rfl
  refine ContinuousLinearMap.ext fun z => WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact congrArg (fun T : WithLp 2 (E × F) →L[ℂ] E => T z) h1
  · exact congrArg (fun T : WithLp 2 (E × F) →L[ℂ] F => T z) h2

omit [CompleteSpace E] [CompleteSpace F] in
theorem smul_sumOp (s : ℂ) (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    s • sumOp A B = sumOp (s • A) (s • B) := rfl

variable {L : ℕ} {G : Fin L → Type*} [∀ k, NormedAddCommGroup (G k)]
  [∀ k, InnerProductSpace ℂ (G k)] [∀ k, CompleteSpace (G k)]

/-- `e^{⊕_k T_k} = ⊕_k e^{T_k}`. -/
theorem exp_piOp (T : ∀ k, G k →L[ℂ] G k) : exp (piOp T) = piOp fun k => exp (T k) := by
  ext x k
  exact congrArg (fun S : PiLp 2 G →L[ℂ] G k => S x)
    (comp_exp_eq (A := piOp T) (B := T k) (D := PiLp.proj 2 G k) rfl)

omit [∀ k, CompleteSpace (G k)] in
theorem smul_piOp (s : ℂ) (T : ∀ k, G k →L[ℂ] G k) : s • piOp T = piOp fun k => s • T k := rfl

end Sums

/-! ### The restriction to an invariant subspace -/

section Restrict

theorem isTopologicalRing_clm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    IsTopologicalRing (E →L[ℂ] E) := inferInstance

/-- Instance search does not find this for a subspace: the topology of `E →L[ℂ] E` is built there from the
subspace topology of `E`, which is the topology of the norm only after unfolding. `NormedSpace.exp` needs it. -/
instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (E : Submodule ℂ H) :
    IsTopologicalRing (E →L[ℂ] E) := isTopologicalRing_clm E

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Q : H →L[ℂ] H} {E : Submodule ℂ H} [CompleteSpace E]

/-- `e^{Q|_E}x = e^Qx` for `x ∈ E`. -/
theorem subtypeL_comp_exp_restrict (hE : ∀ x ∈ E, Q x ∈ E) :
    E.subtypeL ∘L exp (Q.restrict hE) = exp Q ∘L E.subtypeL :=
  comp_exp_eq (A := Q.restrict hE) (B := Q) (D := E.subtypeL) rfl

theorem coe_exp_restrict (hE : ∀ x ∈ E, Q x ∈ E) (x : E) :
    (exp (Q.restrict hE) x : H) = exp Q (x : H) :=
  congrArg (fun T : E →L[ℂ] H => T x) (subtypeL_comp_exp_restrict hE)

omit [CompleteSpace H] [CompleteSpace E] in
theorem smul_restrict (hE : ∀ x ∈ E, Q x ∈ E) (s : ℂ) :
    s • Q.restrict hE = (s • Q).restrict fun x hx => E.smul_mem s (hE x hx) := rfl

/-- `e^{Q|_E} = P_E e^Q|_E`. -/
theorem exp_restrict_eq (hE : ∀ x ∈ E, Q x ∈ E) :
    exp (Q.restrict hE) = E.orthogonalProjectionOnto ∘L exp Q ∘L E.subtypeL := by
  rw [← subtypeL_comp_exp_restrict hE, ← ContinuousLinearMap.comp_assoc]
  ext x; simp

/-- `(e^{Q|_E})* = P_E(e^Q)*|_E`. -/
theorem adjoint_exp_restrict (hE : ∀ x ∈ E, Q x ∈ E) :
    adjoint (exp (Q.restrict hE)) =
      E.orthogonalProjectionOnto ∘L adjoint (exp Q) ∘L E.subtypeL := by
  rw [exp_restrict_eq, adjoint_comp, adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto, ContinuousLinearMap.comp_assoc]

/-- `‖e^{Q|_E}‖ ≤ ‖e^Q‖`. -/
theorem norm_exp_restrict_le (hE : ∀ x ∈ E, Q x ∈ E) : ‖exp (Q.restrict hE)‖ ≤ ‖exp Q‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [← Submodule.norm_coe, coe_exp_restrict]
  exact le_opNorm _ _

end Restrict

/-! ### The *-homomorphism `X ↦ JXJ*` of an isometry -/

section Isometry

variable {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (J : K →ₗᵢ[ℂ] E)

/-- `J*J = I`. -/
theorem adjoint_apply_self_of_isometry (x : K) : adjoint J.toContinuousLinearMap (J x) = x := by
  refine ext_inner_right ℂ fun y => ?_
  rw [adjoint_inner_left]
  exact J.inner_map_map x y

theorem adjoint_comp_self_of_isometry :
    adjoint J.toContinuousLinearMap ∘L J.toContinuousLinearMap = ContinuousLinearMap.id ℂ K :=
  ContinuousLinearMap.ext (adjoint_apply_self_of_isometry J)

/-- `‖J*x‖ ≤ ‖x‖`. -/
theorem norm_adjoint_apply_le (x : E) : ‖adjoint J.toContinuousLinearMap x‖ ≤ ‖x‖ := by
  refine (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [adjoint.norm_map]
  exact J.norm_toContinuousLinearMap_le

/-- **`Φ_J(X) = JXJ*`**, a `*`-homomorphism; it maps `I` to the projection `JJ*`. -/
def conjHom : (K →L[ℂ] K) →⋆ₙₐ[ℂ] (E →L[ℂ] E) where
  toFun X := J.toContinuousLinearMap ∘L X ∘L adjoint J.toContinuousLinearMap
  map_smul' c X := by ext x; simp
  map_zero' := by ext x; simp
  map_add' X Y := by ext x; simp
  map_mul' X Y := by
    ext x
    change J (X (Y _)) = J (X (adjoint J.toContinuousLinearMap (J (Y _))))
    rw [adjoint_apply_self_of_isometry]
  map_star' X := by
    rw [star_eq_adjoint, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]

theorem conjHom_apply (X : K →L[ℂ] K) :
    conjHom J X = J.toContinuousLinearMap ∘L X ∘L adjoint J.toContinuousLinearMap := rfl

/-- `Φ_J(X)J = JX`. -/
theorem conjHom_comp (X : K →L[ℂ] K) :
    conjHom J X ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L X := by
  rw [conjHom_apply, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    adjoint_comp_self_of_isometry, ContinuousLinearMap.comp_id]

/-- `J*Φ_J(X) = XJ*`. -/
theorem adjoint_comp_conjHom (X : K →L[ℂ] K) :
    adjoint J.toContinuousLinearMap ∘L conjHom J X = X ∘L adjoint J.toContinuousLinearMap := by
  rw [conjHom_apply, ← ContinuousLinearMap.comp_assoc, adjoint_comp_self_of_isometry,
    ContinuousLinearMap.id_comp]

/-- `‖JXJ*‖ ≤ ‖X‖`. -/
theorem norm_conjHom_le (X : K →L[ℂ] K) : ‖conjHom J X‖ ≤ ‖X‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  change ‖J (X (adjoint J.toContinuousLinearMap x))‖ ≤ _
  rw [J.norm_map]
  exact (le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_adjoint_apply_le J x) (norm_nonneg _))

/-- `p(JXJ*) = Jp(X)J*` if `p(0) = 0`. -/
theorem aeval_conjHom {p : ℂ[X]} (hp : p.coeff 0 = 0) (X : K →L[ℂ] K) :
    aeval (conjHom J X) p = conjHom J (aeval X p) := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.2 hp
  have h := comp_aeval_eq (conjHom_comp J X).symm q
  have hc1 : conjHom J X * aeval (conjHom J X) q = aeval (conjHom J X) q * conjHom J X := by
    have h := congrArg (aeval (conjHom J X)) (mul_comm Polynomial.X q)
    rwa [map_mul, map_mul, aeval_X] at h
  have hc : X ∘L aeval X q = aeval X q ∘L X := by
    have h := congrArg (aeval X) (mul_comm Polynomial.X q)
    rwa [map_mul, map_mul, aeval_X] at h
  rw [map_mul, map_mul, aeval_X, aeval_X, hc1]
  change aeval (conjHom J X) q ∘L (J.toContinuousLinearMap ∘L X ∘L _) =
    J.toContinuousLinearMap ∘L (X ∘L aeval X q) ∘L _
  rw [← ContinuousLinearMap.comp_assoc, ← h, hc]
  rfl

/-- **`e^{JAJ*} = Je^AJ* + (I − JJ*)`.** -/
theorem exp_conjHom (A : K →L[ℂ] K) :
    exp (conjHom J A) = conjHom J (exp A) + (1 - conjHom J 1) := by
  have h1 : exp (conjHom J A) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L exp A :=
    (comp_exp_eq (conjHom_comp J A).symm).symm
  -- `e^{JAJ*}` is the identity on the kernel of `J*`
  have h2 : exp (conjHom J A) ∘L (1 - conjHom J 1) = 1 - conjHom J 1 := by
    have h0 : (1 - conjHom J 1) ∘L (0 : E →L[ℂ] E) = conjHom J A ∘L (1 - conjHom J 1) := by
      ext x
      change _ = J (A (adjoint J.toContinuousLinearMap
        (x - J (adjoint J.toContinuousLinearMap x))))
      rw [map_sub, adjoint_apply_self_of_isometry]; simp
    rw [← comp_exp_eq h0, exp_zero]; rfl
  ext x
  have hx : x = J (adjoint J.toContinuousLinearMap x) + (1 - conjHom J 1 : E →L[ℂ] E) x := by
    exact (add_sub_cancel (J (adjoint J.toContinuousLinearMap x)) x).symm
  conv_lhs => rw [hx, map_add]
  exact congrArg₂ (· + ·)
    (congrArg (fun T : K →L[ℂ] E => T (adjoint J.toContinuousLinearMap x)) h1)
    (congrArg (fun T : E →L[ℂ] E => T x) h2)

end Isometry

end TwoSided
