/-
TwoSided/Basic/FormNorm.lean — norms of forms on orthogonal sums.

Paper labels: `lem:formnorm` (Lemma 2.5).

  Lemma 2.5. "Let H = ⊕_{j∈Λ} H_j be an orthogonal sum of finitely many Hilbert spaces, let β be a bilinear
  form on H, and let m_{jk} ≥ 0 (j,k ∈ Λ) be numbers such that
     |β(v,w)| ≤ m_{jk}‖v‖‖w‖   for all v ∈ H_j and w ∈ H_k.
  (a) ‖β‖² ≤ (max_j Σ_k m_{jk})(max_k Σ_j m_{jk}).
  (b) If m_{jk} = 0 for all j ≠ k, then ‖β‖ ≤ max_j m_{jj}."
                                                    (`formNorm_le_sqrt_of_blocks`, `formNorm_le_of_diag`)

The orthogonal sum is `PiLp 2 H`, and `v ∈ H_j` is the vector `PiLp.single 2 j v`. The maxima are replaced by
upper bounds `R`, `C`, `M`; and `‖β‖² ≤ RC` is stated as `‖β‖ ≤ √(RC)`. The
norm of a form is `InvSubset.formNorm`, which is defined on finite-dimensional spaces; each part comes first as
a bound for `|β(v,w)|`, which needs no dimension. `InvSubset.formNorm_sumForm` is (b) for two summands.
-/
import InvSubset.Blocks.MatrixNorm

open Finset

noncomputable section

namespace TwoSided

open InvSubset

/-- Schur's test for a sum over `S × T`. -/
theorem sum_sum_mul_le_sqrt {Λ : Type*} {S T : Finset Λ} {m : Λ → Λ → ℝ} (hm : ∀ j k, 0 ≤ m j k)
    {R C : ℝ} (hR : ∀ j ∈ S, ∑ k ∈ T, m j k ≤ R) (hC : ∀ k ∈ T, ∑ j ∈ S, m j k ≤ C)
    {a b : Λ → ℝ} :
    ∑ j ∈ S, ∑ k ∈ T, m j k * a j * b k ≤
      √(R * C) * (√(∑ j ∈ S, a j ^ 2) * √(∑ k ∈ T, b k ^ 2)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp
  rcases T.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · simp
  have hR0 : 0 ≤ R := (sum_nonneg fun _ _ => hm _ _).trans (hR j₀ hj₀)
  have hC0 : 0 ≤ C := (sum_nonneg fun _ _ => hm _ _).trans (hC k₀ hk₀)
  have hA : ∑ x ∈ S ×ˢ T, (√(m x.1 x.2) * a x.1) ^ 2 ≤ R * ∑ j ∈ S, a j ^ 2 := by
    rw [sum_product, mul_sum]
    refine sum_le_sum fun j hj => ?_
    simp only [mul_pow, Real.sq_sqrt (hm _ _)]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hR j hj) (sq_nonneg _)
  have hB : ∑ x ∈ S ×ˢ T, (√(m x.1 x.2) * b x.2) ^ 2 ≤ C * ∑ k ∈ T, b k ^ 2 := by
    rw [sum_product_right, mul_sum]
    refine sum_le_sum fun k hk => ?_
    simp only [mul_pow, Real.sq_sqrt (hm _ _)]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hC k hk) (sq_nonneg _)
  have h1 : ∑ j ∈ S, ∑ k ∈ T, m j k * a j * b k =
      ∑ x ∈ S ×ˢ T, (√(m x.1 x.2) * a x.1) * (√(m x.1 x.2) * b x.2) := by
    rw [sum_product]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    linear_combination (-(a j * b k)) * Real.mul_self_sqrt (hm j k)
  have hSa : 0 ≤ ∑ j ∈ S, a j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [h1, ← Real.sqrt_mul hSa, ← Real.sqrt_mul (mul_nonneg hR0 hC0)]
  refine Real.le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  calc _ ≤ (R * ∑ j ∈ S, a j ^ 2) * (C * ∑ k ∈ T, b k ^ 2) :=
        mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hR0 hSa)
    _ = _ := by ring

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {H : Λ → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℂ (H j)] {β : PiLp 2 H →ₗ[ℂ] PiLp 2 H →ₗ[ℂ] ℂ} {m : Λ → Λ → ℝ}

omit [∀ j, InnerProductSpace ℂ (H j)] in
theorem eq_sum_single (v : PiLp 2 H) : v = ∑ j, PiLp.single 2 j (v j) := by
  ext k
  simp [WithLp.ofLp_sum]

omit [DecidableEq Λ] [∀ j, InnerProductSpace ℂ (H j)] in
theorem norm_eq_sqrt_sum (v : PiLp 2 H) : ‖v‖ = √(∑ j, ‖v j‖ ^ 2) := by
  rw [← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg _)]

/-- "Since `β(v,w) = Σ_{j,k} β(v_j,w_k)`, `|β(v,w)| ≤ Σ_{j,k} m_{jk}‖v_j‖‖w_k‖`." -/
theorem norm_apply_le_sum_sum
    (hβ : ∀ j k (v : H j) (w : H k),
      ‖β (PiLp.single 2 j v) (PiLp.single 2 k w)‖ ≤ m j k * ‖v‖ * ‖w‖) (v w : PiLp 2 H) :
    ‖β v w‖ ≤ ∑ j, ∑ k, m j k * ‖v j‖ * ‖w k‖ := by
  conv_lhs => rw [eq_sum_single v, eq_sum_single w]
  simp only [map_sum, LinearMap.sum_apply]
  rw [sum_comm]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun k _ => hβ j k _ _))

/-- **Lemma 2.5(a)**, as a bound for `|β(v,w)|`. -/
theorem norm_apply_le_sqrt_of_blocks (hm : ∀ j k, 0 ≤ m j k)
    (hβ : ∀ j k (v : H j) (w : H k),
      ‖β (PiLp.single 2 j v) (PiLp.single 2 k w)‖ ≤ m j k * ‖v‖ * ‖w‖)
    {R C : ℝ} (hR : ∀ j, ∑ k, m j k ≤ R) (hC : ∀ k, ∑ j, m j k ≤ C) (v w : PiLp 2 H) :
    ‖β v w‖ ≤ √(R * C) * ‖v‖ * ‖w‖ := by
  rw [norm_eq_sqrt_sum v, norm_eq_sqrt_sum w, mul_assoc]
  exact (norm_apply_le_sum_sum hβ v w).trans
    (sum_sum_mul_le_sqrt hm (fun j _ => hR j) fun k _ => hC k)

/-- **Lemma 2.5(b)**, as a bound for `|β(v,w)|`. -/
theorem norm_apply_le_of_diag
    (hβ : ∀ j (v w : H j), ‖β (PiLp.single 2 j v) (PiLp.single 2 j w)‖ ≤ m j j * ‖v‖ * ‖w‖)
    (h0 : ∀ j k, j ≠ k → ∀ (v : H j) (w : H k), β (PiLp.single 2 j v) (PiLp.single 2 k w) = 0)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ j, m j j ≤ M) (v w : PiLp 2 H) :
    ‖β v w‖ ≤ M * ‖v‖ * ‖w‖ := by
  have h := norm_apply_le_sqrt_of_blocks (β := β) (m := fun j k => if j = k then M else 0)
    (R := M) (C := M) (fun j k => by split_ifs <;> [exact hM0; exact le_rfl])
    (fun j k v w => by
      split_ifs with hjk
      · subst hjk
        exact (hβ j v w).trans (by gcongr; exact hM j)
      · rw [h0 j k hjk, norm_zero, zero_mul, zero_mul])
    (fun j => by simp) (fun k => by simp) v w
  rwa [Real.sqrt_mul_self hM0] at h

section FiniteDimensional

variable [∀ j, FiniteDimensional ℂ (H j)]

/-- **Lemma 2.5(a).** -/
theorem formNorm_le_sqrt_of_blocks (hm : ∀ j k, 0 ≤ m j k)
    (hβ : ∀ j k (v : H j) (w : H k),
      ‖β (PiLp.single 2 j v) (PiLp.single 2 k w)‖ ≤ m j k * ‖v‖ * ‖w‖)
    {R C : ℝ} (hR : ∀ j, ∑ k, m j k ≤ R) (hC : ∀ k, ∑ j, m j k ≤ C) :
    formNorm β ≤ √(R * C) :=
  formNorm_le_of_bound β (Real.sqrt_nonneg _) (norm_apply_le_sqrt_of_blocks hm hβ hR hC)

/-- **Lemma 2.5(b).** -/
theorem formNorm_le_of_diag
    (hβ : ∀ j (v w : H j), ‖β (PiLp.single 2 j v) (PiLp.single 2 j w)‖ ≤ m j j * ‖v‖ * ‖w‖)
    (h0 : ∀ j k, j ≠ k → ∀ (v : H j) (w : H k), β (PiLp.single 2 j v) (PiLp.single 2 k w) = 0)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ j, m j j ≤ M) : formNorm β ≤ M :=
  formNorm_le_of_bound β hM0 (norm_apply_le_of_diag hβ h0 hM0 hM)

end FiniteDimensional

end TwoSided
