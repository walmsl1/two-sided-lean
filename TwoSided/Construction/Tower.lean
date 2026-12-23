/-
TwoSided/Construction/Tower.lean — Lemma 6.1: the construction gives a tower of norm type.

Paper labels: `lem:istower` (Lemma 6.1), `subsec:construction` (Section 6.1), `eq:budget` (6.1),
`eq:tails` (6.2), `eq:tails2` (6.3), `def:normtower` (Definition 3.1), `thm:normtower` (Theorem 3.2),
`one:prop:nrs` (Proposition 4.5), `one:def:step` (Definition 4.3).

  Lemma 6.1. "The construction of Section 6.1 can be carried out at every level, and ‖t_n‖ ≤ θ(1 − 2^{−n}) for
  every n. The blocks (K_n,t_n,e_n), the isometries V_n, the *-homomorphisms Φ_n, the operators W_n^±, the
  numbers τ_{n+1}, ν_{n+1}, μ_{n+1}, and η_{n+1}, the polynomials q_n, the signs σ_n, and the integers c_n form a
  tower of norm type, whose separation levels are the even numbers and which satisfies the hypotheses of
  Theorem 3.2(d) and (e)."

  Proof. "The sums τ̃_k. From (6.1), for every k,
     τ̃_k = Σ_{j>k} τ_j ≤ Σ_{j>k} 2^{−j} min{θ, 2^{−k}/L(t_k), 2^{−kd_k}/d_k} ≤ min{θ, 2^{−k}/L(t_k), 2^{−kd_k}/d_k},   (6.2)
  and, if k is odd, the fourth number in (6.1) at the levels n ≥ k+1 gives
     τ̃_{k+1} = Σ_{j≥k+2} τ_j ≤ η_{k+1}/(c_k e^{2c_k}).                                                       (6.3)
  […] (N2) At an even level d_{n+1} = D'd_n ≥ 4d_n, because D' ≥ D ≥ 4 by Definition 4.3, and d_{n+1} ≥ d_n at
  every level, so d_n → ∞; and L(t_k)τ̃_k ≤ 2^{−k} by (6.2). (N4) […] For the second sentence, the last number in (6.1) gives
  ν_{n+1} ≤ 7L(t_n)τ_{n+1} ≤ 2^{−n−3}μ̄_n for every n; that is, ν_j ≤ 2^{−j−2}μ̄_{j−1} for j ≥ 1. If n_0 is even and
  j ≥ n_0+2, then μ̄_{j−1} ≤ μ_{n_0+1}, and so
     Σ_{j≥n_0+2} ν_j ≤ μ_{n_0+1} Σ_{j≥n_0+2} 2^{−j−2} = 2^{−n_0−3}μ_{n_0+1} ≤ μ_{n_0+1}/4.
  (N5) is Proposition 4.5(b) […]. (N6) The first two conditions are (X2) and (X3) with η = η_{n+1}; the third is
  (6.3) for k = n; and η_{n+1} = τ_{n+1} ≤ 2^{−n−1} → 0. […] That of (d) holds by the choice of the pairs
  (q_n,σ_n), and that of (e) holds because (d_kτ̃_k)^{1/d_k} ≤ 2^{−k} by (6.2)."

Lean: `Params.tower` is the tower; `Params.tauTail_le_M` is (6.2) and (6.3) in one, `τ̃_k ≤ min{θ, M_k}`.
`Params.richTargets` and `Params.tower_quasi` are the hypotheses of Theorem 3.2(d) and (e). In (N2) only
`d_{n+1} ≥ 2d_n` is used, which is what `SepStep` has. Differences: `DEVIATIONS.md`, TS-6.
-/
import TwoSided.Construction.Next

open Polynomial ContinuousLinearMap NormedSpace Filter Topology

noncomputable section

namespace TwoSided

open InvSubset

/-! ### A geometric sum -/

theorem hasSum_half_pow (k : ℕ) (C : ℝ) :
    HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (k + 1 + j) * C) ((1 / 2 : ℝ) ^ k * C) := by
  have h := (hasSum_geometric_two.mul_left ((1 / 2 : ℝ) ^ (k + 1))).mul_right C
  convert h using 1
  · ext j; rw [pow_add]
  · rw [pow_succ]; ring

/-- If `0 ≤ τ_j ≤ 2^{−j}C` for `j > k`, then the `τ_j`, `j > k`, are summable, and `τ̃_k ≤ 2^{−k}C`. -/
theorem tauTail_le {τ : ℕ → ℝ} {k : ℕ} {C : ℝ} (h0 : ∀ j, 0 ≤ τ (k + 1 + j))
    (h : ∀ j, τ (k + 1 + j) ≤ (1 / 2 : ℝ) ^ (k + 1 + j) * C) :
    Summable (fun j => τ (k + 1 + j)) ∧ tauTail τ k ≤ (1 / 2 : ℝ) ^ k * C := by
  have hs := hasSum_half_pow k C
  have h1 : Summable fun j => τ (k + 1 + j) := Summable.of_nonneg_of_le h0 h hs.summable
  exact ⟨h1, (h1.tsum_le_tsum h hs.summable).trans_eq hs.tsum_eq⟩

namespace Params

variable (P : Params)

/-! ### The numbers -/

/-- `τ_j`, with `τ_{n+1}` from (6.1); `τ_0` means nothing. -/
def τseq (j : ℕ) : ℝ := P.tauNext (j - 1)

/-- `ν_j`. -/
def νseq (j : ℕ) : ℝ := (P.stp (j - 1)).ν

/-- `μ_j`. -/
def μseq (j : ℕ) : ℝ := (P.stp (j - 1)).μ

theorem tauNext_pos (n : ℕ) : 0 < P.tauNext n := (P.lev_good n).tau_pos P.θ_pos

theorem M_antitone : Antitone fun n => (P.lev n).M := antitone_nat_of_succ_le fun n => (P.stp n).M_le

theorem μb_antitone : Antitone fun n => (P.lev n).μb :=
  antitone_nat_of_succ_le fun n => (P.stp n).μb_le

theorem τseq_nonneg (k j : ℕ) : 0 ≤ P.τseq (k + 1 + j) := (P.tauNext_pos _).le

theorem τseq_eq (k j : ℕ) : P.τseq (k + 1 + j) = P.tauNext (k + j) := by
  unfold τseq; congr 1; omega

/-- (6.2), with `θ`. -/
theorem tauTail_le_theta (k : ℕ) :
    Summable (fun j => P.τseq (k + 1 + j)) ∧ tauTail P.τseq k ≤ (1 / 2 : ℝ) ^ k * P.θ := by
  refine tauTail_le (P.τseq_nonneg k) fun j => ?_
  rw [P.τseq_eq, show k + 1 + j = k + j + 1 by omega]
  exact State.tau_le_theta

/-- **(6.2) and (6.3)**: `τ̃_k ≤ 2^{−k}M_k ≤ M_k`, and `M_k` is at most `2^{−k}/L(t_k)`, `2^{−kd_k}/d_k` and, if `k ≥ 1` is
even, `η_k/(c_{k−1}e^{2c_{k−1}})`. -/
theorem tauTail_le_M (k : ℕ) : tauTail P.τseq k ≤ (P.lev k).M := by
  have hM := (P.lev_good k).M_pos
  refine (tauTail_le (C := (P.lev k).M) (P.τseq_nonneg k) fun j => ?_).2.trans
    (mul_le_of_le_one_left hM.le (pow_le_one₀ (by norm_num) (by norm_num)))
  rw [P.τseq_eq, show k + 1 + j = k + j + 1 by omega]
  exact State.tau_le_M.trans
    (mul_le_mul_of_nonneg_left (P.M_antitone (Nat.le_add_right k j)) (by positivity))

theorem tauTail_nonneg (k : ℕ) : 0 ≤ tauTail P.τseq k := tsum_nonneg (P.τseq_nonneg k)

/-- `ν_{n+1} ≤ 2^{−n−3}μ̄_n`. -/
theorem ν_le (n : ℕ) : (P.stp n).ν ≤ (1 / 2 : ℝ) ^ (n + 3) * (P.lev n).μb :=
  (P.stp n).ν_le.trans (P.lev_good n).seven_mul_tau_le

/-- (N4), second sentence. -/
theorem ν_tail {n₀ : ℕ} (hn : Even n₀) (N : ℕ) :
    ∑ j ∈ Finset.Ico (n₀ + 2) N, P.νseq j ≤ P.μseq (n₀ + 1) / 4 := by
  have hμ : 0 < (P.stp n₀).μ := (P.stp n₀).μ_pos
  change _ ≤ (P.stp n₀).μ / 4
  rw [Finset.sum_Ico_eq_sum_range]
  -- `ν_j ≤ 2^{−j−2}μ̄_{j−1} ≤ 2^{−j−2}μ_{n_0+1}` for `j = n_0 + 2 + i`
  have h1 : ∀ i, P.νseq (n₀ + 2 + i) ≤ (1 / 2 : ℝ) ^ (n₀ + 3 + 1 + i) * (P.stp n₀).μ := fun i => by
    have h2 : P.νseq (n₀ + 2 + i) = (P.stp (n₀ + 1 + i)).ν := by
      unfold νseq
      rw [show n₀ + 2 + i - 1 = n₀ + 1 + i by omega]
    rw [h2, show n₀ + 3 + 1 + i = n₀ + 1 + i + 3 by omega]
    exact (P.ν_le _).trans (mul_le_mul_of_nonneg_left
      ((P.μb_antitone (Nat.le_add_right (n₀ + 1) i)).trans ((P.stp n₀).μb_le_μ hn)) (by positivity))
  have hs := hasSum_half_pow (n₀ + 3) (P.stp n₀).μ
  calc ∑ i ∈ Finset.range (N - (n₀ + 2)), P.νseq (n₀ + 2 + i)
      ≤ ∑ i ∈ Finset.range (N - (n₀ + 2)), (1 / 2 : ℝ) ^ (n₀ + 3 + 1 + i) * (P.stp n₀).μ :=
        Finset.sum_le_sum fun i _ => h1 i
    _ ≤ (1 / 2 : ℝ) ^ (n₀ + 3) * (P.stp n₀).μ :=
        sum_le_hasSum _ (fun i _ => by positivity) hs
    _ ≤ (P.stp n₀).μ / 4 := by
        have h3 : (1 / 2 : ℝ) ^ (n₀ + 3) ≤ 1 / 4 := by
          rw [pow_add]
          have : (1 / 2 : ℝ) ^ n₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          norm_num; linarith
        nlinarith

/-- `n + 2 ≤ 2d_n`, and `n + 3 ≤ 2d_n` for odd `n`; so `d_n → ∞`. -/
theorem two_mul_d_ge (n : ℕ) :
    n + 2 ≤ 2 * (P.lev n).A.d ∧ (¬ Even n → n + 3 ≤ 2 * (P.lev n).A.d) := by
  induction n with
  | zero => exact ⟨by have := (P.lev 0).A.isBlock.1; omega, fun h => absurd Even.zero h⟩
  | succ n ih =>
    by_cases hn : Even n
    · have := (P.stp n).dim_sep hn
      exact ⟨by omega, fun _ => by omega⟩
    · have := (P.stp n).dim_le
      have h1 : Even (n + 1) := by rw [Nat.even_add_one]; exact hn
      have := ih.2 hn
      exact ⟨by omega, fun h => absurd h1 h⟩

/-- `L(t_k)τ̃_k ≤ 2^{−k}`. -/
theorem L_mul_tauTail_le (k : ℕ) : (P.lev k).L * tauTail P.τseq k ≤ (1 / 2 : ℝ) ^ k := by
  have h := ((P.tauTail_le_M k).trans (P.lev_good k).M_own).trans (min_le_left _ _)
  rwa [le_div_iff₀ (P.lev k).L_pos, mul_comm] at h

/-- `d_kτ̃_k ≤ 2^{−kd_k}`. -/
theorem d_mul_tauTail_le (k : ℕ) :
    ((P.lev k).A.d : ℝ) * tauTail P.τseq k ≤ (1 / 2 : ℝ) ^ (k * (P.lev k).A.d) := by
  have h := ((P.tauTail_le_M k).trans (P.lev_good k).M_own).trans (min_le_right _ _)
  rwa [le_div_iff₀ (P.lev k).A.d_pos, mul_comm] at h

theorem tauNext_le (n : ℕ) : P.tauNext n ≤ (1 / 2 : ℝ) ^ (n + 1) :=
  State.tau_le_theta.trans (mul_le_of_le_one_right (by positivity) P.θ_le_one)

theorem tendsto_half_pow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-! ### Lemma 6.1 -/

/-- **Lemma 6.1**: the tower of norm type of Section 6.1. Its separation levels are the even numbers, and
`η_{n+1} = τ_{n+1}`. -/
def tower : NTower where
  K n := (P.lev n).A.K
  d n := (P.lev n).A.d
  t n := (P.lev n).A.t
  e n := (P.lev n).A.e
  isBlock n := (P.lev n).A.isBlock
  e_norm n := (P.lev n).A.e_norm
  d_zero := rfl
  t_zero := rfl
  t_norm n := (P.lev_good n).norm_le_one P.θ_pos P.θ_le_one
  V n := (P.stp n).V
  Φ n := (P.stp n).Φ
  Wp n := (P.stp n).Wp
  Wm n := (P.stp n).Wm
  τ := P.τseq
  ν := P.νseq
  μ := P.μseq
  η := P.τseq
  sep n := Even n
  q n := (P.x n).1
  σ n := (P.x n).2
  c n := (P.stp n).c
  τ_pos := P.tauNext_pos
  τ_summable := by
    have h := (P.tauTail_le_theta 0).1
    simpa only [zero_add, add_comm 1] using h
  τ_sum := by
    have h := (P.tauTail_le_theta 0).2
    simp only [tauTail, zero_add, add_comm 1, pow_zero, one_mul] at h
    exact h.trans P.θ_le_one
  ν_pos n := (P.stp n).ν_pos
  sep_infinite N := ⟨2 * N, by omega, even_two_mul N⟩
  μ_pos n _ := (P.stp n).μ_pos
  σ_sign n _ := (P.x_mem n).2.2
  c_pos n _ := (P.stp n).c_pos
  η_pos n _ := P.tauNext_pos n
  N1_inter n := (P.stp n).N1_inter
  N1_near n := (P.stp n).N1_near
  N2_d := tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by
    have := (P.two_mul_d_ge n).1
    omega⟩
  N2_L := squeeze_zero (fun n => mul_nonneg (P.lev n).L_pos.le (P.tauTail_nonneg n))
    P.L_mul_tauTail_le tendsto_half_pow
  N3_Wp n := (P.stp n).N3_Wp
  N3_Wm n := (P.stp n).N3_Wm
  N3_bessel n := (P.stp n).N3_bessel
  N4 n := (P.stp n).N4
  N4_tail n₀ hn N := P.ν_tail hn N
  N5 n hn := (P.stp n).N5 hn
  N6_fwd n hn := ((P.stp n).holdsX hn).X2_fwd
  N6_adj n hn := ((P.stp n).holdsX hn).X2_adj
  N6_norm n hn := ((P.stp n).holdsX hn).X3
  N6_tail n hn := by
    -- (6.3)
    have h := (P.tauTail_le_M (n + 1)).trans ((P.stp n).M_le_conv hn)
    have hc : (0 : ℝ) < (P.stp n).c := by exact_mod_cast (P.stp n).c_pos
    rwa [le_div_iff₀ (by positivity), mul_comm] at h
  N6_tendsto ε hε := by
    obtain ⟨N, hN⟩ := (tendsto_half_pow.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    exact ⟨N, fun n hn _ => (P.tauNext_le n).trans_lt (hN (n + 1) (by omega))⟩

/-- `‖t_n‖ ≤ θ(1 − 2^{−n})`. -/
theorem norm_t_le (n : ℕ) : ‖P.tower.t n‖ ≤ P.θ * (1 - (1 / 2 : ℝ) ^ n) := (P.lev_good n).norm_t

/-- `τ̃_0 = Σ_{j≥1} τ_j ≤ θ`. -/
theorem tauTail_zero_le : tauTail P.tower.τ 0 ≤ P.θ := by
  have h := (P.tauTail_le_theta 0).2
  rwa [pow_zero, one_mul] at h

/-- **The hypothesis of Theorem 3.2(d)**, if every pair is chosen for infinitely many odd `n`. -/
theorem richTargets (h : ∀ y ∈ TargetPairs, ∀ N, ∃ n, N ≤ n ∧ ¬ Even n ∧ P.x n = y) :
    P.tower.RichTargets := by
  intro q hq hq0 σ hσ N
  obtain ⟨n, h1, h2, h3⟩ := h (q, σ) ⟨hq, hq0, hσ⟩ N
  exact ⟨n, h1, h2, congrArg Prod.fst h3, congrArg Prod.snd h3⟩

/-- **The hypothesis of Theorem 3.2(e)**: `(d_kτ̃_k)^{1/d_k} ≤ 2^{−k}`. -/
theorem tower_quasi : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k =>
    ((P.tower.d (φ k) : ℝ) * tauTail P.tower.τ (φ k)) ^ (1 / (P.tower.d (φ k) : ℝ))) atTop (𝓝 0) := by
  have h0 : ∀ k, 0 ≤ (P.tower.d k : ℝ) * tauTail P.tower.τ k := fun k =>
    mul_nonneg (Nat.cast_nonneg _) (P.tauTail_nonneg k)
  refine ⟨id, strictMono_id, squeeze_zero (fun k => Real.rpow_nonneg (h0 k) _) (fun k => ?_)
    tendsto_half_pow⟩
  have hd : (P.lev k).A.d ≠ 0 := by have := (P.lev k).A.isBlock.1; omega
  calc ((P.tower.d k : ℝ) * tauTail P.tower.τ k) ^ (1 / (P.tower.d k : ℝ))
      ≤ (((1 / 2 : ℝ) ^ k) ^ (P.lev k).A.d) ^ (1 / ((P.lev k).A.d : ℝ)) := by
        refine Real.rpow_le_rpow (h0 k) ?_ (by positivity)
        rw [← pow_mul]
        exact P.d_mul_tauTail_le k
    _ = (1 / 2 : ℝ) ^ k := by rw [one_div ((P.lev k).A.d : ℝ), Real.pow_rpow_inv_natCast (by positivity) hd]

end Params

end TwoSided
