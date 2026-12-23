import InvSubset.IH.Nilpotent.NZeta
import InvSubset.IH.Shift.Pairing

/-!
# Von Neumann's inequality for the truncated shift

Paper labels: `eq:vN` (5.2), `subsec:expconv` (Section 5.1).

Paper (`two_sided.tex`), Section 5.1:

> *Functions of the truncated shift.* If `F` is a function which is analytic in a neighborhood of the
> closed unit disc, with the Taylor coefficients `[F]_k` at `0`, we put `F(U_N) = Σ_{k<N} [F]_k U_N^k`.
> Since `U_N^N = 0`, the map `F ↦ F(U_N)` is linear and multiplicative. Moreover
> (5.2)  `‖F(U_N)‖ ≤ max_{|z|=1} |F(z)|`.
> This is von Neumann's inequality for the contraction `U_N`; here is the proof in this case. […]

**Lean.** `U_N` is `InvSubset.truncShift N`. The inequality is stated for polynomials:
`norm_aeval_truncShift_le`, with any bound `M` of `|p|` on the unit circle in place of the maximum.

**Where Lean differs from the paper** (`DEVIATIONS.md`, V1 and V2). The paper identifies `ℂ^N` with a
subspace of `L²` of the circle. Here `ℂ^N` is embedded into `ℓ²(ℤ)`, which is the same space seen
through the Fourier coefficients: `p(U_N)` is the compression of `p(W)`, where `W` is the bilateral
shift. `W` is unitary, so `p(W)` is normal, its norm is its spectral radius, and its spectrum is the
image under `p` of a subset of the unit circle.
-/

open Polynomial ContinuousLinearMap InvSubset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace TwoSided

local notation "ℓ²(" ι ")" => lp (fun _ : ι => ℂ) 2

/-! ### Polynomials in the bilateral shift -/

theorem biSh_mem_unitary : biSh ∈ unitary (ℓ²(ℤ) →L[ℂ] ℓ²(ℤ)) := by
  rw [Unitary.mem_iff, star_eq_adjoint]
  constructor <;> · ext x n; simp [mul_apply_eq_comp]

instance : Nontrivial ℓ²(ℤ) :=
  ⟨lp.single 2 (0 : ℤ) (1 : ℂ), 0, fun h => by
    have := lp.norm_single (E := fun _ : ℤ => ℂ) (p := 2) (by norm_num) (0 : ℤ) (1 : ℂ)
    rw [h] at this; simp at this⟩

/-- An operator which commutes with `A` commutes with `p(A)`. -/
theorem commute_aeval {A B : ℓ²(ℤ) →L[ℂ] ℓ²(ℤ)} (h : Commute B A) (p : ℂ[X]) :
    Commute B (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n c =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_right c B).mul_right (h.pow_right n)

/-- `‖p(W)‖ ≤ M` if `|p| ≤ M` on the unit circle; `W` is the bilateral shift. -/
theorem norm_aeval_biSh_le (p : ℂ[X]) {M : ℝ} (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M) :
    ‖aeval biSh p‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 norm_one)
  have hn : IsStarNormal (aeval biSh p) := by
    have h1 : Commute (star biSh) biSh := by rw [star_eq_adjoint]; exact commute_adjoint_biSh
    have h2 : Commute (star (aeval biSh p)) biSh := by
      have h3 := (commute_aeval h1 p).star_star
      rw [star_star] at h3
      exact h3.symm
    exact ⟨commute_aeval h2 p⟩
  have h := IsStarNormal.spectralRadius_eq_nnnorm (aeval biSh p)
  have h1 : spectralRadius ℂ (aeval biSh p) ≤ (M.toNNReal : ENNReal) := by
    rw [spectralRadius_eq_of_unital, spectrum.map_polynomial_aeval]
    refine iSup₂_le ?_
    rintro _ ⟨z, hz, rfl⟩
    have h2 : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary biSh_mem_unitary hz
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hM0]
    exact hM z h2
  rw [h, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hM0] at h1
  exact h1

/-! ### The compression to `ℂ^N` -/

variable {N : ℕ}

theorem natCast_val_injective (N : ℕ) : Function.Injective fun j : Fin N => ((j : ℕ) : ℤ) :=
  Nat.cast_injective.comp Fin.val_injective

/-- The inclusion of `ℂ^N` in `ℓ²(ℤ)`, `u_j ↦ e_j` for `0 ≤ j < N`. -/
def inclFin (N : ℕ) : EuclideanSpace ℂ (Fin N) →ₗᵢ[ℂ] ℓ²(ℤ) :=
  (lpExtend (fun j : Fin N => ((j : ℕ) : ℤ)) (natCast_val_injective N)).comp
    (lpPiLpₗᵢ (fun _ : Fin N => ℂ) ℂ).symm.toLinearIsometry

theorem inclFin_apply (x : EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    inclFin N x ((j : ℕ) : ℤ) = x j :=
  lpExtend_apply _ (natCast_val_injective N) _ j

theorem inclFin_apply_of_neg (x : EuclideanSpace ℂ (Fin N)) {n : ℤ} (hn : n < 0) :
    inclFin N x n = 0 :=
  lpExtend_apply_of_not _ (natCast_val_injective N) _ fun i => by omega

theorem adjoint_inclFin_apply (f : ℓ²(ℤ)) (j : Fin N) :
    adjoint (inclFin N).toContinuousLinearMap f j = f ((j : ℕ) : ℤ) := by
  have h0 : inclFin N (EuclideanSpace.single j 1) = lp.single 2 ((j : ℕ) : ℤ) (1 : ℂ) := by
    ext n
    by_cases hn : ∃ i : Fin N, ((i : ℕ) : ℤ) = n
    · obtain ⟨i, rfl⟩ := hn
      rw [inclFin_apply]
      by_cases hi : i = j
      · subst hi; simp
      · have : ((i : ℕ) : ℤ) ≠ ((j : ℕ) : ℤ) := fun h => hi (natCast_val_injective N h)
        simp [hi, this]
    · have h1 : inclFin N (EuclideanSpace.single j 1) n = 0 :=
        lpExtend_apply_of_not _ (natCast_val_injective N) _ fun i hi => hn ⟨i, hi⟩
      have h2 : n ≠ ((j : ℕ) : ℤ) := fun h => hn ⟨j, h.symm⟩
      rw [h1, lp.single_apply_ne _ _ _ h2]
  have h1 := EuclideanSpace.inner_single_left (𝕜 := ℂ) j (1 : ℂ)
    (adjoint (inclFin N).toContinuousLinearMap f)
  have h2 := lp.inner_single_left (𝕜 := ℂ) ((j : ℕ) : ℤ) (1 : ℂ) f
  rw [adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap, h0, h2] at h1
  simpa using h1.symm

/-- `p(U_N)` is the compression of `p(W)` to `ℂ^N`. -/
theorem aeval_truncShift_eq (p : ℂ[X]) (x : EuclideanSpace ℂ (Fin N)) :
    aeval (truncShift N) p x =
      adjoint (inclFin N).toContinuousLinearMap (aeval biSh p (inclFin N x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_apply, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul, smul_apply, map_smul]
    congr 1
    ext i
    rw [truncShift_pow_apply, adjoint_inclFin_apply, biSh_pow_apply]
    split_ifs with h
    · rw [inclFin_apply_of_neg _ (by omega)]
    · have h1 : ((i : ℕ) : ℤ) - n = (((i : ℕ) - n : ℕ) : ℤ) := by omega
      rw [h1]
      exact (inclFin_apply x ⟨(i : ℕ) - n, (Nat.sub_le _ _).trans_lt i.2⟩).symm

/-- **(5.2), `eq:vN`, for polynomials.** -/
theorem norm_aeval_truncShift_le (p : ℂ[X]) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M) : ‖aeval (truncShift N) p‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 norm_one)
  refine opNorm_le_bound _ hM0 fun x => ?_
  rw [aeval_truncShift_eq]
  have h1 : ‖adjoint (inclFin N).toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact (inclFin N).norm_toContinuousLinearMap_le
  calc _ ≤ 1 * ‖aeval biSh p (inclFin N x)‖ := le_of_opNorm_le _ h1 _
    _ ≤ 1 * (M * ‖inclFin N x‖) := by
        gcongr; exact le_of_opNorm_le _ (norm_aeval_biSh_le p hM) _
    _ = M * ‖x‖ := by rw [one_mul, LinearIsometry.norm_map]

end TwoSided
