/-
TwoSided/Tower/Limit.lean — the limit operator of a tower of norm type: Theorem 3.2(a), (c), (e).

Paper labels: `thm:normtower` (Theorem 3.2), `subsec:limit` (Section 3.3), `subsec:convlevels` (Section 3.5),
`eq:c1` (3.10), `eq:hat` (3.5), `eq:lip` (3.1), `eq:exp` (3.2), `eq:amp` (3.7), `eq:amp-n` (3.8),
`def:normtower` (Definition 3.1), `sec:proof` (Section 6).

  Theorem 3.2. "(a) The operators ι_nt_nι_n* converge in the strong-* topology to an operator T on ℓ² with
  ‖T‖ ≤ 1, the limit operator of the tower. For every n there is an operator t̂_n on ℓ² with t̂_n^{d_n} = 0,
  ‖t̂_n‖ ≤ 1, ‖T − t̂_n‖ ≤ τ̃_n, and such that for every entire function h
     h(t̂_n)ι_n = ι_nh(t_n),  h(t̂_n)*ι_n = ι_nh(t_n)*,  ‖h(t̂_n)‖ = ‖h(t_n)‖.                       (3.5)
  In particular T is a limit in norm of nilpotent operators, and ‖T^{d_n}‖ ≤ d_nτ̃_n."
                                                    (`NTower.exists_isLimit`, `NTower.IsLimit.norm_pow_le`)
  "(c) If n is a conversion level and E_n = e^{σ_nc_nT} − q_n(T), then
     max{‖E_nι_n‖, ‖E_n*ι_n‖} ≤ 2η_{n+1} + |q_n'|₁τ̃_n,
     ‖e^{σ_nc_nT}‖ ≤ max{1,‖q_n(T)‖} + 2η_{n+1} + |q_n'|₁τ̃_n."               (`NTower.IsLimit.convBound`)
  "(e) If (d_nτ̃_n)^{1/d_n} → 0 along some sequence of levels, then T is quasinilpotent."
                                                                           (`NTower.IsLimit.spectrum_eq`)

  Proof of (a), end. "By (3.7) and (N1), ‖t̂_{n+1} − t̂_n‖ ≤ τ_{n+1}. Since Σ_j τ_j < ∞, the operators t̂_n
  converge in norm to an operator T, and ‖T‖ ≤ 1 and ‖T − t̂_n‖ ≤ Σ_{j>n} τ_j = τ̃_n. By (3.8) for X = t_n and for
  X = t_n*, ι_nt_nι_n* = t̂_nP_n and (ι_nt_nι_n*)* = ι_nt_n*ι_n* = t̂_n*P_n. Since t̂_n → T and t̂_n* → T* in norm
  and P_n → I strongly, the operators ι_nt_nι_n* converge to T in the strong-* topology."

  Proof of (c). "… By (3.2) for the operators σcT and σct̂_{n+1}, by part (a), τ̃_{n+1} ≤ 1, and (N6),
     ‖e^{σcT} − e^{σct̂_{n+1}}‖ ≤ cτ̃_{n+1}e^{c(1+τ̃_{n+1})} ≤ ce^{2c}τ̃_{n+1} ≤ η_{n+1}."       (3.10)   (`eq_c1`)

  Section 6. "‖T‖ ≤ ‖t̂_0‖ + τ̃_0": this is `NTower.IsLimit.norm_le_add` for n = 0.
-/
import TwoSided.Tower.Hat
import TwoSided.Basic.Estimates

open Polynomial Filter Topology ContinuousLinearMap NormedSpace

noncomputable section

namespace TwoSided

open InvSubset

namespace NTower

variable (𝔗 : NTower)

/-! ### The tails `τ̃_n` -/

theorem summable_tail (n : ℕ) : Summable fun j => 𝔗.τ (n + 1 + j) := by
  refine ((summable_nat_add_iff n).2 𝔗.τ_summable).congr fun j => ?_
  rw [show j + n + 1 = n + 1 + j by omega]

theorem tauTail_nonneg (n : ℕ) : 0 ≤ tauTail 𝔗.τ n :=
  tsum_nonneg fun j => by
    rw [show n + 1 + j = n + j + 1 by omega]; exact (𝔗.τ_pos _).le

/-- `τ̃_n = τ_{n+1} + τ̃_{n+1}`. -/
theorem tauTail_eq (n : ℕ) : tauTail 𝔗.τ n = 𝔗.τ (n + 1) + tauTail 𝔗.τ (n + 1) := by
  rw [tauTail, (𝔗.summable_tail n).tsum_eq_zero_add, tauTail]
  congr 1
  exact tsum_congr fun j => by rw [show n + 1 + (j + 1) = n + 1 + 1 + j by omega]

/-- `τ̃_n ≤ 1`. -/
theorem tauTail_le_one (n : ℕ) : tauTail 𝔗.τ n ≤ 1 := by
  induction n with
  | zero =>
    refine le_trans (le_of_eq ?_) 𝔗.τ_sum
    exact tsum_congr fun j => by rw [show 0 + 1 + j = j + 1 by omega]
  | succ n ih => linarith [𝔗.tauTail_eq n, 𝔗.τ_pos n]

/-! ### Theorem 3.2(a) -/

variable {𝔗} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2}

/-- `‖t̂_{n+1} − t̂_n‖ ≤ τ_{n+1}`. -/
theorem norm_hat_succ_sub_le (hι : IsNEmbedding 𝔗 ι) (n : ℕ) :
    ‖hι.hat (n + 1) (𝔗.t (n + 1)) - hι.hat n (𝔗.t n)‖ ≤ 𝔗.τ (n + 1) := by
  rw [← hι.hat_succ n, ← map_sub]
  exact (hι.norm_hat_le _ _).trans (𝔗.N1_near n)

private theorem tendsto_clm_apply {A : ℕ → L2 →L[ℂ] L2} {B : L2 →L[ℂ] L2} {y : ℕ → L2} {z : L2}
    (hA : Tendsto A atTop (𝓝 B)) (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => A n (y n)) atTop (𝓝 (B z)) :=
  (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := L2) (F := L2)).continuous.continuousAt.tendsto.comp
    (hA.prodMk_nhds hy)

/-- **Theorem 3.2(a)**: a tower of norm type has a limit operator. -/
theorem exists_isLimit (hι : IsNEmbedding 𝔗 ι) : ∃ T : L2 →L[ℂ] L2, 𝔗.IsLimit ι T := by
  let R : ℕ → L2 →L[ℂ] L2 := fun n => hι.hat n (𝔗.t n)
  have hd (n : ℕ) : dist (R n) (R n.succ) ≤ 𝔗.τ (n + 1) := by
    rw [dist_comm, dist_eq_norm]; exact norm_hat_succ_sub_le hι n
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ hd 𝔗.τ_summable)
  have hR (n : ℕ) : ‖R n‖ ≤ 1 := (hι.norm_hat_le n _).trans (𝔗.t_norm n)
  have hnear (n : ℕ) : ‖T - R n‖ ≤ tauTail 𝔗.τ n := by
    rw [← dist_eq_norm, dist_comm]
    refine (dist_le_tsum_of_dist_le_of_tendsto _ hd 𝔗.τ_summable hT n).trans_eq ?_
    exact tsum_congr fun j => by rw [show n + j + 1 = n + 1 + j by omega]
  refine ⟨T, ⟨fun x => ?_, fun x => ?_, ?_, fun n => ⟨R n, hι.isHat (hnear n)⟩⟩⟩
  · refine (tendsto_clm_apply hT (hι.tendsto_proj x)).congr fun n => ?_
    exact hι.hat_iota_self n _ _
  · have hT' : Tendsto (fun n => adjoint (R n)) atTop (𝓝 (adjoint T)) :=
      (adjoint.continuous.tendsto T).comp hT
    refine (tendsto_clm_apply hT' (hι.tendsto_proj x)).congr fun n => ?_
    have h : adjoint (R n) = hι.hat n (adjoint (𝔗.t n)) := (map_star (hι.hat n) (𝔗.t n)).symm
    rw [h]
    exact hι.hat_iota_self n _ _
  · exact le_of_tendsto hT.norm (Eventually.of_forall hR)

namespace IsLimit

variable {T : L2 →L[ℂ] L2} (hT : 𝔗.IsLimit ι T)

include hT

/-- `‖T‖ ≤ ‖t_n‖ + τ̃_n`. -/
theorem norm_le_add (n : ℕ) : ‖T‖ ≤ ‖𝔗.t n‖ + tauTail 𝔗.τ n := by
  obtain ⟨R, hR⟩ := hT.exists_hat n
  have h1 : ‖R‖ = ‖𝔗.t n‖ := by simpa using hR.aeval_norm X
  have h2 := norm_add_le R (T - R)
  rw [add_sub_cancel, h1] at h2
  exact h2.trans (add_le_add_right hR.near _)

/-- `‖T^{d_n}‖ ≤ d_nτ̃_n`. -/
theorem norm_pow_le (n : ℕ) : ‖T ^ 𝔗.d n‖ ≤ 𝔗.d n * tauTail 𝔗.τ n := by
  obtain ⟨R, hR⟩ := hT.exists_hat n
  have h := norm_pow_sub_pow_le' hT.norm_le hR.norm_le (𝔗.d n)
  rw [hR.pow_eq_zero, sub_zero, one_pow, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left hR.near (Nat.cast_nonneg _))

/-! ### Theorem 3.2(c) -/

/-- **(3.10)**: `‖e^{σ_nc_nT} − e^{σ_nc_nt̂_{n+1}}‖ ≤ η_{n+1}` at a conversion level `n`. -/
theorem eq_c1 {n : ℕ} (hn : ¬ 𝔗.sep n) {R : L2 →L[ℂ] L2} (hR : 𝔗.IsHat ι T (n + 1) R) :
    ‖exp (((𝔗.σ n * 𝔗.c n : ℤ) : ℂ) • T) - exp (((𝔗.σ n * 𝔗.c n : ℤ) : ℂ) • R)‖ ≤
      𝔗.η (n + 1) := by
  set s : ℂ := ((𝔗.σ n * 𝔗.c n : ℤ) : ℂ) with hs
  have hsn : ‖s‖ = 𝔗.c n := by
    rcases 𝔗.σ_sign n hn with h | h <;> simp [hs, h]
  have ht0 := 𝔗.tauTail_nonneg (n + 1)
  have ht1 := 𝔗.tauTail_le_one (n + 1)
  have h1 : ‖s • T - s • R‖ ≤ 𝔗.c n * tauTail 𝔗.τ (n + 1) := by
    have h0 : s • T - s • R = s • (T - R) := (smul_sub s T R).symm
    rw [h0, norm_smul, hsn]; gcongr; exact hR.near
  have h2 : ‖s • T‖ ≤ 𝔗.c n := by
    rw [norm_smul, hsn]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hT.norm_le
  calc ‖exp (s • T) - exp (s • R)‖
      ≤ ‖s • T - s • R‖ * Real.exp (‖s • T‖ + ‖s • T - s • R‖) := norm_exp_sub_exp_le _ _
    _ ≤ 𝔗.c n * tauTail 𝔗.τ (n + 1) * Real.exp (2 * 𝔗.c n) := by
        gcongr
        have : (𝔗.c n : ℝ) * tauTail 𝔗.τ (n + 1) ≤ 𝔗.c n :=
          mul_le_of_le_one_right (Nat.cast_nonneg _) ht1
        linarith
    _ = 𝔗.c n * Real.exp (2 * 𝔗.c n) * tauTail 𝔗.τ (n + 1) := by ring
    _ ≤ 𝔗.η (n + 1) := 𝔗.N6_tail n hn

/-- `‖q(t̂_n) − q(T)‖ ≤ |q'|₁τ̃_n`. -/
theorem norm_aeval_hat_sub_le {n : ℕ} {R : L2 →L[ℂ] L2} (hR : 𝔗.IsHat ι T n R) (q : ℂ[X]) :
    ‖aeval R q - aeval T q‖ ≤ l1 (derivative q) * tauTail 𝔗.τ n := by
  rw [norm_sub_rev]
  exact (norm_aeval_sub_aeval_le_l1 hT.norm_le hR.norm_le q).trans
    (mul_le_mul_of_nonneg_left hR.near (Finset.sum_nonneg fun _ _ => norm_nonneg _))

omit hT in
/-- The common step of the two estimates in (c): three terms. `A`, `A'`, `B`, `B'` are `e^{σcT}`,
`e^{σct̂_{n+1}}`, `q(T)`, `q(t̂_n)`, or their adjoints. -/
private theorem norm_three_terms (hι : IsNEmbedding 𝔗 ι) {n : ℕ} {A A' B B' : L2 →L[ℂ] L2}
    {x : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1)} {y : 𝔗.K n →L[ℂ] 𝔗.K n} {a b c : ℝ}
    (hA' : A' ∘L (ι (n + 1)).toContinuousLinearMap = (ι (n + 1)).toContinuousLinearMap ∘L x)
    (hB' : B' ∘L (ι n).toContinuousLinearMap = (ι n).toContinuousLinearMap ∘L y)
    (h1 : ‖A - A'‖ ≤ a)
    (h2 : ‖x ∘L (𝔗.V n).toContinuousLinearMap - (𝔗.V n).toContinuousLinearMap ∘L y‖ ≤ b)
    (h3 : ‖B' - B‖ ≤ c) : ‖(A - B) ∘L (ι n).toContinuousLinearMap‖ ≤ a + b + c := by
  have ha := (norm_nonneg _).trans h1
  have hb := (norm_nonneg _).trans h2
  have hc := (norm_nonneg _).trans h3
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  have e1 : A' (ι n v) = ι (n + 1) (x (𝔗.V n v)) := by
    rw [← hι.1]; exact congrArg (fun S : 𝔗.K (n + 1) →L[ℂ] L2 => S (𝔗.V n v)) hA'
  have e2 : B' (ι n v) = ι (n + 1) (𝔗.V n (y v)) := by
    rw [hι.1]; exact congrArg (fun S : 𝔗.K n →L[ℂ] L2 => S v) hB'
  have key : (A - B) (ι n v) = (A - A') (ι n v) + ι (n + 1) (x (𝔗.V n v) - 𝔗.V n (y v)) +
      (B' - B) (ι n v) := by
    rw [map_sub, ← e1, ← e2]; simp only [_root_.sub_apply]; abel
  change ‖(A - B) (ι n v)‖ ≤ _
  rw [key, add_mul, add_mul]
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact (le_of_opNorm_le _ h1 _).trans_eq (by rw [LinearIsometry.norm_map])
  · rw [LinearIsometry.norm_map]; exact le_of_opNorm_le _ h2 v
  · exact (le_of_opNorm_le _ h3 _).trans_eq (by rw [LinearIsometry.norm_map])

/-- **Theorem 3.2(c)**. -/
theorem convBound (hι : IsNEmbedding 𝔗 ι) : 𝔗.ConvBound ι T := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩ <;>
    obtain ⟨R, hR⟩ := hT.exists_hat n <;>
    obtain ⟨R', hR'⟩ := hT.exists_hat (n + 1) <;>
    have h1 := hT.eq_c1 hn hR' <;>
    have h3 := hT.norm_aeval_hat_sub_le hR (𝔗.q n)
  · rw [two_mul]
    exact norm_three_terms hι (hR'.exp_fwd _) (hR.aeval_fwd _) h1 (𝔗.N6_fwd n hn) h3
  · rw [two_mul, map_sub]
    refine norm_three_terms hι (hR'.exp_adj _) (hR.aeval_adj _) ?_ (𝔗.N6_adj n hn) ?_
    · rwa [← map_sub, adjoint.norm_map]
    · rwa [← map_sub, adjoint.norm_map]
  · have h4 := 𝔗.N6_norm n hn
    rw [← hR'.exp_norm, ← hR.aeval_norm] at h4
    have h5 := norm_le_norm_add_norm_sub' (exp (((𝔗.σ n * 𝔗.c n : ℤ) : ℂ) • T))
      (exp (((𝔗.σ n * 𝔗.c n : ℤ) : ℂ) • R'))
    have h6 := norm_le_norm_add_norm_sub' (aeval R (𝔗.q n)) (aeval T (𝔗.q n))
    have h7 : max 1 ‖aeval R (𝔗.q n)‖ ≤
        max 1 ‖aeval T (𝔗.q n)‖ + l1 (derivative (𝔗.q n)) * tauTail 𝔗.τ n := by
      have h0 := (norm_nonneg _).trans h3
      refine max_le ?_ ?_
      · linarith [le_max_left 1 ‖aeval T (𝔗.q n)‖]
      · linarith [le_max_right 1 ‖aeval T (𝔗.q n)‖]
    linarith

/-! ### Theorem 3.2(e) -/

/-- **Theorem 3.2(e)**: if `(d_nτ̃_n)^{1/d_n} → 0` along a sequence `φ` of levels, then `σ(T) = {0}`. -/
theorem spectrum_eq {φ : ℕ → ℕ} (hφ : Tendsto (fun k =>
    ((𝔗.d (φ k) : ℝ) * tauTail 𝔗.τ (φ k)) ^ (1 / (𝔗.d (φ k) : ℝ))) atTop (𝓝 0)) :
    spectrum ℂ T = {0} := by
  have : Nontrivial L2 := ⟨⟨unitVec 0, 0, orthonormal_unitVec.ne_zero 0⟩⟩
  refine (spectrum.nonempty T).subset_singleton_iff.1 fun z hz => ?_
  -- `|z| ≤ ‖T^{d_n}‖^{1/d_n} ≤ (d_nτ̃_n)^{1/d_n}`
  have hz' (k : ℕ) : ‖z‖ ≤ ((𝔗.d (φ k) : ℝ) * tauTail 𝔗.τ (φ k)) ^ (1 / (𝔗.d (φ k) : ℝ)) := by
    have hd : 𝔗.d (φ k) ≠ 0 := Nat.one_le_iff_ne_zero.1 (𝔗.isBlock _).1
    have h1 : ‖z ^ 𝔗.d (φ k)‖ ≤ ‖T ^ 𝔗.d (φ k)‖ :=
      spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow T _ hz)
    rw [norm_pow] at h1
    calc ‖z‖ = (‖z‖ ^ 𝔗.d (φ k)) ^ (1 / (𝔗.d (φ k) : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) hd]
      _ ≤ _ := by
          gcongr
          exact h1.trans (hT.norm_pow_le _)
  exact norm_le_zero_iff.1 (ge_of_tendsto hφ (Eventually.of_forall hz'))

end IsLimit

end NTower

end TwoSided
