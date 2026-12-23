/-
TwoSided/Tower/Paths.lean — Lemma 3.3, averaging over sequences of signs.

Paper labels: `lem:paths` (Lemma 3.3), `eq:tw-contraction` (3.9), `def:normtower` (Definition 3.1),
`subsec:limit` (Section 3.3), `subsec:cyclic` (Section 3.4).

  Section 3.4. "For operators A_+,A_− on K_n put
     𝒞_n(A_+,A_−) = ½ Σ_± (W_n^±)*A_±W_n^±,
   an operator on K_{n+1}; it is the operator that occurs in (N4). The map 𝒞_n is linear, and
     ‖𝒞_n(A_+,A_−)‖ ≤ max{‖A_+‖, ‖A_−‖}."                                    (3.9)   (`NTower.norm_Cavg_le`)

  Lemma 3.3 (averaging over sequences of signs). "Let n_1 ≤ N be levels of a tower of norm type. For a
  sequence of signs ω = (ω_{n_1},…,ω_{N−1}) ∈ {+,−}^{N−n_1} put
     W_ω = W_{n_1}^{ω_{n_1}} ⋯ W_{N−1}^{ω_{N−1}} : K_N → K_{n_1}
  (the identity if N = n_1), and write 𝔼 for the average over the 2^{N−n_1} sequences ω.
  (a) W_ωV_{N,n_1} = I for every ω, and 𝔼‖W_ωu‖² ≤ ‖u‖² for every u ∈ K_N.
                                                       (`NTower.Wpath_Vpath`, `NTower.avg_norm_sq_le`)
  (b) For every family (p_ω)_ω of tests in 𝒯_{n_1} there is a test p ∈ 𝒯_N with
     ‖p(t_N) − 𝔼[W_ω*p_ω(t_{n_1})W_ω]‖ ≤ Σ_{j=n_1+1}^N ν_j."                  (`NTower.exists_test_pathOp`)

Encoding, as in the first paper's file `InvSubset/IH/Cyclic/Paths.lean`, from which `Signs` (the sequences of
signs of length `k`) and `avg` (the average `𝔼`) are imported:
* `N = n₁ + k`. A sequence of length `k + 1` is a pair `(ω, σ)`, `σ` its last entry (`true` is `+`), as in the
  paper's proof. `Wsgn n σ` is `W_n^σ`, `Wpath n₁ k ω` is `W_ω`, `Vpath n₁ k` is `V_{N,n₁}`, `Cavg n` is `𝒞_n`, and
  `pathOp n₁ k p` is `𝔼[W_ω*p_ω(t_{n₁})W_ω]`.
The proof is the paper's, by induction on `k`; it uses (N3) and the first sentence of (N4).
-/
import TwoSided.Tower.Defs
import InvSubset.IH.Cyclic.Paths

open Polynomial ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

namespace NTower

variable (𝔗 : NTower)

/-- `W_n^σ` -/
def Wsgn (n : ℕ) (σ : Bool) : 𝔗.K (n + 1) →L[ℂ] 𝔗.K n := if σ then 𝔗.Wp n else 𝔗.Wm n

/-- `W_ω = W_{n₁}^{ω_{n₁}} ⋯ W_{N−1}^{ω_{N−1}}`, `N = n₁ + k`. -/
def Wpath (n₁ : ℕ) : ∀ k, Signs k → (𝔗.K (n₁ + k) →L[ℂ] 𝔗.K n₁)
  | 0, _ => ContinuousLinearMap.id ℂ _
  | k + 1, ω => Wpath n₁ k ω.1 ∘L 𝔗.Wsgn (n₁ + k) ω.2

/-- The order of the factors, for a sequence `(a, b, c)`: `W_ω = W_n^a W_{n+1}^b W_{n+2}^c`. -/
example (n : ℕ) (a b c : Bool) (v : 𝔗.K (n + 3)) :
    𝔗.Wpath n 3 ((((), a), b), c) v = 𝔗.Wsgn n a (𝔗.Wsgn (n + 1) b (𝔗.Wsgn (n + 2) c v)) := rfl

theorem Wsgn_V (n : ℕ) (σ : Bool) (v : 𝔗.K n) : 𝔗.Wsgn n σ (𝔗.V n v) = v := by
  cases σ
  · exact 𝔗.N3_Wm n v
  · exact 𝔗.N3_Wp n v

/-- `V_{N,n₁} = V_{N−1} ⋯ V_{n₁}`, `N = n₁ + k` (Section 3.3). -/
def Vpath (n₁ : ℕ) : ∀ k, 𝔗.K n₁ →ₗᵢ[ℂ] 𝔗.K (n₁ + k)
  | 0 => LinearIsometry.id
  | k + 1 => (𝔗.V (n₁ + k)).comp (Vpath n₁ k)

/-- **Lemma 3.3(a)**, first half: `W_ω V_{N,n₁} = I`. -/
theorem Wpath_Vpath (n₁ k : ℕ) (ω : Signs k) (v : 𝔗.K n₁) :
    𝔗.Wpath n₁ k ω (𝔗.Vpath n₁ k v) = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 𝔗.Wpath n₁ k ω.1 (𝔗.Wsgn (n₁ + k) ω.2 (𝔗.V (n₁ + k) (𝔗.Vpath n₁ k v))) = v
    rw [Wsgn_V]
    exact ih ω.1

/-- **Lemma 3.3(a)**, second half: `𝔼‖W_ω z‖² ≤ ‖z‖²` for every `z ∈ K_N`. -/
theorem avg_norm_sq_le (n₁ k : ℕ) (z : 𝔗.K (n₁ + k)) :
    avg ℝ k (fun ω => ‖𝔗.Wpath n₁ k ω z‖ ^ 2) ≤ ‖z‖ ^ 2 := by
  induction k with
  | zero => rw [avg_zero]; exact le_rfl
  | succ k ih =>
    rw [avg_succ]
    have h1 := ih (𝔗.Wp (n₁ + k) z)
    have h2 := ih (𝔗.Wm (n₁ + k) z)
    have h3 := 𝔗.N3_bessel (n₁ + k) z
    rw [smul_eq_mul]
    refine le_trans ?_ h3
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)

/-- `𝒞_n(A₊, A₋) = ½ Σ_± (W_n^±)^* A_± W_n^±`. -/
def Cavg (n : ℕ) (Ap Am : 𝔗.K n →L[ℂ] 𝔗.K n) : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1) :=
  (1 / 2 : ℂ) • (adjoint (𝔗.Wp n) ∘L Ap ∘L 𝔗.Wp n +
    adjoint (𝔗.Wm n) ∘L Am ∘L 𝔗.Wm n)

theorem inner_Cavg (n : ℕ) (Ap Am : 𝔗.K n →L[ℂ] 𝔗.K n) (v w : 𝔗.K (n + 1)) :
    ⟪w, 𝔗.Cavg n Ap Am v⟫_ℂ =
      (1 / 2 : ℂ) * (⟪𝔗.Wp n w, Ap (𝔗.Wp n v)⟫_ℂ + ⟪𝔗.Wm n w, Am (𝔗.Wm n v)⟫_ℂ) := by
  simp only [Cavg, smul_apply, add_apply,
    comp_apply, inner_smul_right, inner_add_right,
    adjoint_inner_right]

/-- `½(‖W⁺v‖‖W⁺w‖ + ‖W⁻v‖‖W⁻w‖) ≤ ‖v‖‖w‖`, from (N3) and Cauchy–Schwarz. -/
theorem half_mul_le (n : ℕ) (v w : 𝔗.K (n + 1)) :
    (‖𝔗.Wp n v‖ * ‖𝔗.Wp n w‖ + ‖𝔗.Wm n v‖ * ‖𝔗.Wm n w‖) / 2 ≤ ‖v‖ * ‖w‖ := by
  have hv := 𝔗.N3_bessel n v
  have hw := 𝔗.N3_bessel n w
  set a := ‖𝔗.Wp n v‖
  set b := ‖𝔗.Wm n v‖
  set c := ‖𝔗.Wp n w‖
  set d := ‖𝔗.Wm n w‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ((a * c + b * d) / 2) ^ 2 ≤ ((a ^ 2 + b ^ 2) / 2) * ((c ^ 2 + d ^ 2) / 2) := by
        nlinarith [sq_nonneg (a * d - b * c)]
    _ ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := mul_le_mul hv hw (by positivity) (by positivity)
    _ = (‖v‖ * ‖w‖) ^ 2 := by ring

/-- **(3.9)**: `‖𝒞_n(A₊, A₋)‖ ≤ max{‖A₊‖, ‖A₋‖}`. -/
theorem norm_Cavg_le (n : ℕ) (Ap Am : 𝔗.K n →L[ℂ] 𝔗.K n) :
    ‖𝔗.Cavg n Ap Am‖ ≤ max ‖Ap‖ ‖Am‖ := by
  set M := max ‖Ap‖ ‖Am‖ with hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun v => ?_
  by_cases h0 : 𝔗.Cavg n Ap Am v = 0
  · rw [h0, norm_zero]; positivity
  have hpos : 0 < ‖𝔗.Cavg n Ap Am v‖ := norm_pos_iff.2 h0
  set w := 𝔗.Cavg n Ap Am v with hw
  have h1 : ‖w‖ ^ 2 ≤ M * (‖v‖ * ‖w‖) := by
    have h2 : (‖w‖ : ℝ) ^ 2 = ‖⟪w, 𝔗.Cavg n Ap Am v⟫_ℂ‖ := by
      rw [← hw, inner_self_eq_norm_sq_to_K]; simp
    rw [h2, 𝔗.inner_Cavg]
    have h3 : ‖⟪𝔗.Wp n w, Ap (𝔗.Wp n v)⟫_ℂ‖ ≤ M * (‖𝔗.Wp n v‖ * ‖𝔗.Wp n w‖) := by
      refine (norm_inner_le_norm _ _).trans ?_
      have := (Ap.le_opNorm (𝔗.Wp n v)).trans
        (mul_le_mul_of_nonneg_right (le_max_left ‖Ap‖ ‖Am‖) (norm_nonneg _))
      nlinarith [norm_nonneg (𝔗.Wp n w)]
    have h4 : ‖⟪𝔗.Wm n w, Am (𝔗.Wm n v)⟫_ℂ‖ ≤ M * (‖𝔗.Wm n v‖ * ‖𝔗.Wm n w‖) := by
      refine (norm_inner_le_norm _ _).trans ?_
      have := (Am.le_opNorm (𝔗.Wm n v)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ‖Ap‖ ‖Am‖) (norm_nonneg _))
      nlinarith [norm_nonneg (𝔗.Wm n w)]
    have h5 := 𝔗.half_mul_le n v w
    rw [norm_mul]
    have h6 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h6]
    have h7 := norm_add_le ⟪𝔗.Wp n w, Ap (𝔗.Wp n v)⟫_ℂ ⟪𝔗.Wm n w, Am (𝔗.Wm n v)⟫_ℂ
    nlinarith [mul_le_mul_of_nonneg_left h5 hM0]
  have : ‖w‖ * ‖w‖ ≤ (M * ‖v‖) * ‖w‖ := by nlinarith
  exact le_of_mul_le_mul_right this hpos

theorem Cavg_sub (n : ℕ) (Ap Am Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) :
    𝔗.Cavg n Ap Am - 𝔗.Cavg n Bp Bm = 𝔗.Cavg n (Ap - Bp) (Am - Bm) := by
  simp only [Cavg, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ← smul_sub]
  congr 1; abel

/-- The operator `𝔼[W_ω^* p_ω(t_{n₁}) W_ω]` of Lemma 3.3(b). -/
def pathOp (n₁ k : ℕ) (p : Signs k → ℂ[X]) : 𝔗.K (n₁ + k) →L[ℂ] 𝔗.K (n₁ + k) :=
  avg ℂ k fun ω => adjoint (𝔗.Wpath n₁ k ω) ∘L aeval (𝔗.t n₁) (p ω) ∘L
    𝔗.Wpath n₁ k ω

theorem inner_pathOp (n₁ k : ℕ) (p : Signs k → ℂ[X]) (v w : 𝔗.K (n₁ + k)) :
    (⟪w, 𝔗.pathOp n₁ k p v⟫_ℂ).re =
      avg ℝ k fun ω => (⟪𝔗.Wpath n₁ k ω w, aeval (𝔗.t n₁) (p ω) (𝔗.Wpath n₁ k ω v)⟫_ℂ).re := by
  simp only [pathOp, avg, smul_apply, sum_apply,
    comp_apply, inner_smul_right, inner_sum,
    adjoint_inner_right, smul_eq_mul]
  have h : (((2 : ℂ) ^ k)⁻¹ : ℂ) = ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.re_ofReal_mul, Complex.re_sum]

theorem pathOp_succ (n₁ k : ℕ) (p : Signs (k + 1) → ℂ[X]) :
    𝔗.pathOp n₁ (k + 1) p =
      𝔗.Cavg (n₁ + k) (𝔗.pathOp n₁ k fun ω => p (ω, true)) (𝔗.pathOp n₁ k fun ω => p (ω, false)) := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  refine Eq.trans ?_ (𝔗.inner_Cavg (n₁ + k) _ _ v w).symm
  rw [pathOp, avg_succ]
  simp only [pathOp, avg, smul_apply, sum_apply, add_apply,
    comp_apply, inner_smul_right, inner_sum,
    inner_add_right, adjoint_inner_right, one_div]
  rfl

/-- **Lemma 3.3(b)**. -/
theorem exists_test_pathOp (n₁ k : ℕ) (p : Signs k → ℂ[X])
    (hp : ∀ ω, p ω ∈ NTests (𝔗.t n₁) (𝔗.d n₁)) :
    ∃ g ∈ NTests (𝔗.t (n₁ + k)) (𝔗.d (n₁ + k)),
      ‖aeval (𝔗.t (n₁ + k)) g - 𝔗.pathOp n₁ k p‖ ≤ ∑ j ∈ Finset.Ico (n₁ + 1) (n₁ + k + 1), 𝔗.ν j := by
  induction k with
  | zero =>
    refine ⟨p (), hp (), ?_⟩
    have : 𝔗.pathOp n₁ 0 p = aeval (𝔗.t n₁) (p ()) := by
      rw [pathOp, avg_zero]
      refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
      simp only [comp_apply, adjoint_inner_right]
      rfl
    rw [this]
    simp
  | succ k ih =>
    obtain ⟨gp, hgp, hp1⟩ := ih (fun ω => p (ω, true)) fun ω => hp _
    obtain ⟨gm, hgm, hm1⟩ := ih (fun ω => p (ω, false)) fun ω => hp _
    obtain ⟨g, hg, h1⟩ := 𝔗.N4 (n₁ + k) gp gm hgp hgm
    refine ⟨g, hg, ?_⟩
    have h2 : ‖𝔗.Cavg (n₁ + k) (aeval (𝔗.t (n₁ + k)) gp) (aeval (𝔗.t (n₁ + k)) gm) -
        𝔗.pathOp n₁ (k + 1) p‖ ≤ ∑ j ∈ Finset.Ico (n₁ + 1) (n₁ + k + 1), 𝔗.ν j := by
      rw [pathOp_succ, Cavg_sub]
      exact (𝔗.norm_Cavg_le _ _ _).trans (max_le hp1 hm1)
    rw [show n₁ + (k + 1) + 1 = (n₁ + k + 1) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have h3 := norm_sub_le_norm_sub_add_norm_sub (aeval (𝔗.t (n₁ + (k + 1))) g)
      (𝔗.Cavg (n₁ + k) (aeval (𝔗.t (n₁ + k)) gp) (aeval (𝔗.t (n₁ + k)) gm)) (𝔗.pathOp n₁ (k + 1) p)
    have h1' : ‖aeval (𝔗.t (n₁ + (k + 1))) g - 𝔗.Cavg (n₁ + k) (aeval (𝔗.t (n₁ + k)) gp)
        (aeval (𝔗.t (n₁ + k)) gm)‖ ≤ 𝔗.ν (n₁ + k + 1) := h1
    linarith

end NTower

end TwoSided
