/-
TwoSided/Tower/Finite.lean — Lemma 3.4, the part of the proof of Theorem 3.2(b) at finite levels.

Paper labels: `lem:finite` (Lemma 3.4), `lem:paths` (Lemma 3.3), `thm:normtower` (Theorem 3.2(b)),
`def:normtower` (Definition 3.1), `subsec:cyclic` (Section 3.4).

  Lemma 3.4. "Let n_0 < N be levels of a tower of norm type, and let μ > 0 be such that
  Σ_{j=n_0+2}^N ν_j ≤ μ/4 and such that the assertion of (N5) holds at the level n_0 with μ in place of
  μ_{n_0+1}: for all v',w' ∈ K_{n_0+1} with ‖v'‖,‖w'‖ ≤ 2 and ‖W_{n_0}^−v'‖,‖W_{n_0}^+w'‖ ≥ ½ there is
  g ∈ 𝒯_{n_0+1} with Re⟨g(t_{n_0+1})v',w'⟩ ≥ μ. Let a,a' ∈ K_{n_0} with 7/8 ≤ ‖a‖,‖a'‖ ≤ 1, and let v,w ∈ K_N
  with ‖v‖,‖w‖ ≤ 1 and
     ‖v − V_{N,n_0}a‖ ≤ 1/8,   ‖w − V_{N,n_0}a'‖ ≤ 1/8.
  Then there is p ∈ 𝒯_N with Re⟨p(t_N)v,w⟩ ≥ μ/4."                             (`NTower.exists_test_finite`)

Route. The paper counts the good sequences: "at least half of the sequences are good", so `Re⟨Cv,w⟩ ≥ μ/2`. Here
the inequality
     Re⟨p_ω(t_{n_0+1})v',w'⟩ ≥ μ(1 − 16‖v' − V_{n_0}a‖² − 16‖w' − V_{n_0}a'‖²),   v' = W_ωv,  w' = W_ωw,
which holds for every sequence `ω`, good or not, is averaged; this gives the same `μ/2`. The first paper's
Lean does the same (`InvSubset/IH/Cyclic/Cyclic.lean`). `N = n₀ + 1 + k`, and the sum over `n_0+2 ≤ j ≤ N` is
written over `Finset.Ico (n₀ + 2) (N + 1)`.
-/
import TwoSided.Tower.Paths
import TwoSided.Basic.Estimates

open Polynomial ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

namespace NTower

variable (𝔗 : NTower)

theorem norm_Wsgn_le (n : ℕ) (σ : Bool) (x : 𝔗.K (n + 1)) (hx : ‖x‖ ≤ 1 / 4) :
    ‖𝔗.Wsgn n σ x‖ ≤ 3 / 8 := by
  have h := 𝔗.N3_bessel n x
  have h2 : ‖𝔗.Wsgn n σ x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    cases σ
    · show ‖𝔗.Wm n x‖ ^ 2 ≤ _; nlinarith [sq_nonneg ‖𝔗.Wp n x‖]
    · show ‖𝔗.Wp n x‖ ^ 2 ≤ _; nlinarith [sq_nonneg ‖𝔗.Wm n x‖]
  nlinarith [norm_nonneg x, norm_nonneg (𝔗.Wsgn n σ x)]

/-- "The assertion of (N5) holds at the level `n₀` with `μ` in place of `μ_{n₀+1}`": the hypothesis on `μ` in
Lemma 3.4. -/
def Separates (n₀ : ℕ) (μ : ℝ) : Prop :=
  ∀ v w : 𝔗.K (n₀ + 1), ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖𝔗.Wm n₀ v‖ → 1 / 2 ≤ ‖𝔗.Wp n₀ w‖ →
    ∃ g ∈ NTests (𝔗.t (n₀ + 1)) (𝔗.d (n₀ + 1)), μ ≤ (⟪w, aeval (𝔗.t (n₀ + 1)) g v⟫_ℂ).re

/-- The choice of `p_ω`: the test of (N5) if `ω` is good, and `0` otherwise. In both cases it satisfies the
stated inequality, which takes the place of "at least half of the sequences are good". -/
theorem exists_test_good {n₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (h5 : 𝔗.Separates n₀ μ)
    {a a' : 𝔗.K n₀} (ha : 7 / 8 ≤ ‖a‖) (ha1 : ‖a‖ ≤ 1) (ha' : 7 / 8 ≤ ‖a'‖) (ha1' : ‖a'‖ ≤ 1) (v w : 𝔗.K (n₀ + 1)) :
    ∃ p ∈ NTests (𝔗.t (n₀ + 1)) (𝔗.d (n₀ + 1)),
      μ * (1 - 16 * ‖v - 𝔗.V n₀ a‖ ^ 2 - 16 * ‖w - 𝔗.V n₀ a'‖ ^ 2) ≤
        (⟪w, aeval (𝔗.t (n₀ + 1)) p v⟫_ℂ).re := by
  by_cases hgood : ‖v - 𝔗.V n₀ a‖ < 1 / 4 ∧ ‖w - 𝔗.V n₀ a'‖ < 1 / 4
  · obtain ⟨hv, hw⟩ := hgood
    have hVa : ‖𝔗.V n₀ a‖ = ‖a‖ := (𝔗.V n₀).norm_map a
    have hVa' : ‖𝔗.V n₀ a'‖ = ‖a'‖ := (𝔗.V n₀).norm_map a'
    have hv2 : ‖v‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub (𝔗.V n₀ a) v
      rw [← norm_neg (𝔗.V n₀ a - v), neg_sub] at this
      linarith
    have hw2 : ‖w‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub (𝔗.V n₀ a') w
      rw [← norm_neg (𝔗.V n₀ a' - w), neg_sub] at this
      linarith
    have key : ∀ (σ : Bool) (x : 𝔗.K (n₀ + 1)) (b : 𝔗.K n₀), 7 / 8 ≤ ‖b‖ → ‖x - 𝔗.V n₀ b‖ < 1 / 4 →
        1 / 2 ≤ ‖𝔗.Wsgn n₀ σ x‖ := by
      intro σ x b hb hx
      have h1 := 𝔗.norm_Wsgn_le n₀ σ _ hx.le
      rw [map_sub, 𝔗.Wsgn_V] at h1
      have h2 := norm_le_norm_add_norm_sub (𝔗.Wsgn n₀ σ x) b
      linarith
    obtain ⟨g, hg, hge⟩ := h5 v w hv2 hw2 (key false v a ha hv) (key true w a' ha' hw)
    refine ⟨g, hg, le_trans ?_ hge⟩
    nlinarith [sq_nonneg ‖v - 𝔗.V n₀ a‖, sq_nonneg ‖w - 𝔗.V n₀ a'‖]
  · refine ⟨0, zero_mem_NTests _ (𝔗.isBlock _).1, ?_⟩
    rw [map_zero, zero_apply, inner_zero_right, Complex.zero_re]
    refine mul_nonpos_of_nonneg_of_nonpos hμ.le ?_
    rw [not_and_or, not_lt, not_lt] at hgood
    rcases hgood with h | h
    · nlinarith [sq_nonneg ‖w - 𝔗.V n₀ a'‖]
    · nlinarith [sq_nonneg ‖v - 𝔗.V n₀ a‖]

/-- **Lemma 3.4**, for `N = n₀ + 1 + k` and `V_{N,n₀} = V_{N,n₀+1}V_{n₀}`. -/
theorem exists_test_finite {n₀ : ℕ} {μ : ℝ} (hμ : 0 < μ) (h5 : 𝔗.Separates n₀ μ)
    {a a' : 𝔗.K n₀} (ha : 7 / 8 ≤ ‖a‖) (ha1 : ‖a‖ ≤ 1) (ha' : 7 / 8 ≤ ‖a'‖) (ha1' : ‖a'‖ ≤ 1) {k : ℕ}
    (hν : ∑ j ∈ Finset.Ico (n₀ + 2) (n₀ + 1 + k + 1), 𝔗.ν j ≤ μ / 4) {v w : 𝔗.K (n₀ + 1 + k)}
    (hv1 : ‖v‖ ≤ 1) (hw1 : ‖w‖ ≤ 1)
    (hv : ‖v - 𝔗.Vpath (n₀ + 1) k (𝔗.V n₀ a)‖ ≤ 1 / 8)
    (hw : ‖w - 𝔗.Vpath (n₀ + 1) k (𝔗.V n₀ a')‖ ≤ 1 / 8) :
    ∃ g ∈ NTests (𝔗.t (n₀ + 1 + k)) (𝔗.d (n₀ + 1 + k)),
      μ / 4 ≤ (⟪w, aeval (𝔗.t (n₀ + 1 + k)) g v⟫_ℂ).re := by
  choose p hp hpge using fun ω : Signs k => 𝔗.exists_test_good hμ h5 ha ha1 ha' ha1'
    (𝔗.Wpath (n₀ + 1) k ω v) (𝔗.Wpath (n₀ + 1) k ω w)
  obtain ⟨g, hg, hgC⟩ := 𝔗.exists_test_pathOp (n₀ + 1) k p hp
  refine ⟨g, hg, ?_⟩
  -- `Re⟨Cv, w⟩ ≥ μ/2`
  have hC : μ / 2 ≤ (⟪w, 𝔗.pathOp (n₀ + 1) k p v⟫_ℂ).re := by
    rw [inner_pathOp]
    refine le_trans ?_ (avg_mono hpge)
    rw [avg_lin]
    have h1 : ∀ (x : 𝔗.K (n₀ + 1 + k)) (b : 𝔗.K n₀),
        ‖x - 𝔗.Vpath (n₀ + 1) k (𝔗.V n₀ b)‖ ≤ 1 / 8 →
        avg ℝ k (fun ω => ‖𝔗.Wpath (n₀ + 1) k ω x - 𝔗.V n₀ b‖ ^ 2) ≤ 1 / 64 := by
      intro x b hx
      have h2 := 𝔗.avg_norm_sq_le (n₀ + 1) k (x - 𝔗.Vpath (n₀ + 1) k (𝔗.V n₀ b))
      simp only [map_sub, Wpath_Vpath] at h2
      refine h2.trans ?_
      nlinarith [norm_nonneg (x - 𝔗.Vpath (n₀ + 1) k (𝔗.V n₀ b))]
    nlinarith [h1 v a hv, h1 w a' hw]
  -- the error of Lemma 3.3(b)
  have hgC' := hgC.trans hν
  have h3 : ‖⟪w, (aeval (𝔗.t (n₀ + 1 + k)) g - 𝔗.pathOp (n₀ + 1) k p) v⟫_ℂ‖ ≤ μ / 4 := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h4 := le_of_opNorm_le _ hgC' v
    have h5 : ‖(aeval (𝔗.t (n₀ + 1 + k)) g - 𝔗.pathOp (n₀ + 1) k p) v‖ ≤ μ / 4 := by
      nlinarith
    nlinarith [norm_nonneg w, norm_nonneg ((aeval (𝔗.t (n₀ + 1 + k)) g - 𝔗.pathOp (n₀ + 1) k p) v)]
  rw [sub_apply, inner_sub_right] at h3
  have h6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h3)).1
  rw [Complex.sub_re] at h6
  linarith

end NTower

end TwoSided
