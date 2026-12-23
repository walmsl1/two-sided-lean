/-
TwoSided/Tower/Cyclic.lean — Theorem 3.2(b): every nonzero vector is cyclic for the limit operator of a tower
and for its adjoint.

Paper labels: `thm:normtower` (Theorem 3.2(b)), `lem:finite` (Lemma 3.4), `eq:testlip` (3.3), `eq:hat` (3.5),
`eq:tw-iota` (3.4), `def:normtower` (Definition 3.1), `subsec:limit` (Section 3.3),
`subsec:cyclic` (Section 3.4), `lem:paths` (Lemma 3.3).

  Theorem 3.2. "For every tower of norm type, with the isometries ι_n : K_n → ℓ² of (3.4), the following
  hold. … (b) Every nonzero vector of ℓ² is cyclic for T and for T*."          (`NTower.IsLimit.isCyclic`)

  Proof. "We show first that for all unit vectors x,y ∈ ℓ² there is a polynomial p with Re⟨p(T)x,y⟩ > 0.
  The order of the choices is: the vectors x and y, a separation level n_0, which gives the number
  μ = μ_{n_0+1}, and then a level N."                               (`NTower.IsLimit.exists_re_inner_pos`)
  "A coarse level. Since P_n → I strongly and there are infinitely many separation levels, there is a
  separation level n_0 with ‖(I−P_{n_0})x‖ ≤ 1/8 and ‖(I−P_{n_0})y‖ ≤ 1/8. … Let a = ι_{n_0}*x and
  a' = ι_{n_0}*y; … For N ≥ n_0+1 let v = ι_N*x and w = ι_N*y. … So for every N ≥ n_0+1 there is p_N ∈ 𝒯_N with
  Re⟨p_N(t_N)v,w⟩ ≥ μ/4."
  "Passage to T. Let δ_N = L(t_N)τ̃_N. By (3.3), applied to the operators T and t̂_N on ℓ², and by part (a),
     ‖p_N(T) − p_N(t̂_N)‖ ≤ L(t_N)‖T − t̂_N‖ ≤ δ_N,   p_N(t̂_N)ι_N = ι_Np_N(t_N), …
  so ‖p_N(T)‖ ≤ 1+δ_N. … and so
     Re⟨p_N(T)x,y⟩ ≥ μ/4 − (1+δ_N)(‖(I−P_N)x‖ + ‖(I−P_N)y‖) − δ_N."
  "Cyclic vectors. Let x ≠ 0, and let M be the closure of {p(T)x : p ∈ ℂ[z]} … For T*, note that ⟨p(T)*x,y⟩ is the
  complex conjugate of ⟨p(T)y,x⟩. …"

The limit operator enters through the hypothesis `𝔗.IsLimit ι T`, that is, Theorem 3.2(a). The facts on the
embeddings that are used here (Section 3.3) are the density of `⋃_n ι_nK_n` and `P_n → I` strongly, from
`TwoSided/Tower/Embed.lean`, and `ι_NV_{N,n} = ι_n` for the maps `Vpath` of Lemma 3.3, in the namespace `TowerAux`.
Route. Cyclicity for `T*` is derived from cyclicity for `T` by orthogonal complements (`isCyclic_adjoint` of the
first paper) and not by a second use of the first step.
-/
import TwoSided.Tower.Finite
import TwoSided.Tower.Limit
import TwoSided.Basic.Exp
import InvSubset.IH.Tower.Hypercyclic

open Polynomial Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

/-! ### The embeddings -/

namespace TowerAux

variable {𝔗 : NTower} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2}

/-- `ι_NV_{N,n₁} = ι_{n₁}` -/
theorem iota_Vpath (hι : IsNEmbedding 𝔗 ι) (n₁ k : ℕ) (v : 𝔗.K n₁) :
    ι (n₁ + k) (𝔗.Vpath n₁ k v) = ι n₁ v := by
  induction k with
  | zero => rfl
  | succ k ih => exact (hι.1 (n₁ + k) (𝔗.Vpath n₁ k v)).trans ih

/-- The subspaces `ι_nK_n` increase with `n`. -/
theorem exists_iota_eq (hι : IsNEmbedding 𝔗 ι) {m n : ℕ} (hmn : m ≤ n) (u : 𝔗.K m) :
    ∃ u' : 𝔗.K n, ι n u' = ι m u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact ⟨_, iota_Vpath hι m k u⟩

/-- `P_n → I` strongly, where `P_n = ι_nι_n*`. -/
theorem tendsto_norm_sub_proj (hι : IsNEmbedding 𝔗 ι) (z : L2) :
    Tendsto (fun n => ‖z - ι n (adjoint (ι n).toContinuousLinearMap z)‖) atTop (𝓝 0) := by
  simpa using ((hι.tendsto_proj z).const_sub z).norm

/-- `τ̃_n → 0` -/
theorem tendsto_tauTail (𝔗 : NTower) : Tendsto (tauTail 𝔗.τ) atTop (𝓝 0) := by
  refine (tendsto_sum_nat_add fun j => 𝔗.τ (j + 1)).congr fun n => ?_
  exact tsum_congr fun j => by rw [show j + n + 1 = n + 1 + j by omega]

end TowerAux

namespace NTower.IsLimit

open TowerAux

variable {𝔗 : NTower} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} {T : L2 →L[ℂ] L2}

/-- "Passage to `T`", for one level `n` and a test `p ∈ 𝒯_n`, with `δ_n = L(t_n)τ̃_n`:
`‖p(T)‖ ≤ 1 + δ_n` and `‖p(T)ι_n − ι_np(t_n)‖ ≤ δ_n`. -/
theorem test_transfer (hT : 𝔗.IsLimit ι T) {n : ℕ} {p : ℂ[X]} (hp : p ∈ NTests (𝔗.t n) (𝔗.d n)) :
    ‖aeval T p‖ ≤ 1 + Lconst (𝔗.t n) (𝔗.d n) * tauTail 𝔗.τ n ∧
      ∀ v, ‖aeval T p (ι n v) - ι n (aeval (𝔗.t n) p v)‖ ≤
        Lconst (𝔗.t n) (𝔗.d n) * tauTail 𝔗.τ n * ‖v‖ := by
  obtain ⟨R, hR⟩ := hT.exists_hat n
  have h1 : ‖aeval T p - aeval R p‖ ≤ Lconst (𝔗.t n) (𝔗.d n) * tauTail 𝔗.τ n :=
    (norm_aeval_sub_aeval_le_Lconst (𝔗.isBlock n) hp hT.norm_le hR.norm_le).trans
      (mul_le_mul_of_nonneg_left hR.near (Lconst_pos _ _).le)
  constructor
  · have h2 : ‖aeval R p‖ ≤ 1 := (hR.aeval_norm p).trans_le hp.2.2
    have h3 := norm_le_norm_add_norm_sub (aeval R p) (aeval T p)
    rw [norm_sub_rev] at h3
    linarith
  · intro v
    have h2 : aeval R p (ι n v) = ι n (aeval (𝔗.t n) p v) :=
      congrArg (fun A : 𝔗.K n →L[ℂ] L2 => A v) (hR.aeval_fwd p)
    have h3 := le_of_opNorm_le _ h1 (ι n v)
    rwa [sub_apply, h2, LinearIsometry.norm_map] at h3

/-- **Theorem 3.2(b)**, first step: for all unit vectors `x, y ∈ ℓ²` there is a polynomial `p` with
`Re⟨p(T)x, y⟩ > 0`. -/
theorem exists_re_inner_pos (hT : 𝔗.IsLimit ι T) (hι : IsNEmbedding 𝔗 ι) {x y : L2}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ∃ p : ℂ[X], 0 < (⟪y, aeval T p x⟫_ℂ).re := by
  have hP := tendsto_norm_sub_proj hι
  -- the coarse level
  obtain ⟨n₀, hn₀, hx0, hy0⟩ : ∃ n₀, 𝔗.sep n₀ ∧
      ‖x - ι n₀ (adjoint (ι n₀).toContinuousLinearMap x)‖ ≤ 1 / 8 ∧
      ‖y - ι n₀ (adjoint (ι n₀).toContinuousLinearMap y)‖ ≤ 1 / 8 := by
    have h := ((hP x).eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num)).and
      ((hP y).eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num))
    obtain ⟨m, hm⟩ := eventually_atTop.1 h
    obtain ⟨n₀, hmn, hs⟩ := 𝔗.sep_infinite m
    exact ⟨n₀, hs, hm n₀ hmn⟩
  have hle1 : ∀ (n : ℕ) {z : L2}, ‖z‖ = 1 → ‖adjoint (ι n).toContinuousLinearMap z‖ ≤ 1 :=
    fun n z hz => (norm_adjoint_apply_le (ι n) z).trans_eq hz
  have hbound : ∀ z : L2, ‖z‖ = 1 →
      ‖z - ι n₀ (adjoint (ι n₀).toContinuousLinearMap z)‖ ≤ 1 / 8 →
      7 / 8 ≤ ‖adjoint (ι n₀).toContinuousLinearMap z‖ := by
    intro z hz hz0
    have h1 := norm_le_norm_add_norm_sub' z (ι n₀ (adjoint (ι n₀).toContinuousLinearMap z))
    rw [hz, LinearIsometry.norm_map] at h1
    linarith
  set μ := 𝔗.μ (n₀ + 1) with hμdef
  have hμ : 0 < μ := 𝔗.μ_pos n₀ hn₀
  -- the fine level
  have hlim : Tendsto (fun n => (1 + Lconst (𝔗.t n) (𝔗.d n) * tauTail 𝔗.τ n) *
      (‖x - ι n (adjoint (ι n).toContinuousLinearMap x)‖ +
        ‖y - ι n (adjoint (ι n).toContinuousLinearMap y)‖) +
      Lconst (𝔗.t n) (𝔗.d n) * tauTail 𝔗.τ n) atTop (𝓝 0) := by
    simpa using ((𝔗.N2_L.const_add 1).mul ((hP x).add (hP y))).add 𝔗.N2_L
  obtain ⟨N, hN1, hN2⟩ := ((eventually_ge_atTop (n₀ + 1)).and
    (hlim.eventually_lt_const (show (0 : ℝ) < μ / 4 by positivity))).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN1
  set N := n₀ + 1 + k with hN
  set v := adjoint (ι N).toContinuousLinearMap x with hv
  set w := adjoint (ι N).toContinuousLinearMap y with hw
  have hdist : ∀ z : L2, ‖z - ι n₀ (adjoint (ι n₀).toContinuousLinearMap z)‖ ≤ 1 / 8 →
      ‖adjoint (ι N).toContinuousLinearMap z - 𝔗.Vpath (n₀ + 1) k
        (𝔗.V n₀ (adjoint (ι n₀).toContinuousLinearMap z))‖ ≤ 1 / 8 := by
    intro z hz
    have h1 : adjoint (ι N).toContinuousLinearMap (ι n₀ (adjoint (ι n₀).toContinuousLinearMap z)) =
        𝔗.Vpath (n₀ + 1) k (𝔗.V n₀ (adjoint (ι n₀).toContinuousLinearMap z)) := by
      rw [← hι.1 n₀, ← iota_Vpath hι (n₀ + 1) k]
      exact adjoint_apply_self_of_isometry _ _
    rw [← h1, ← map_sub]
    exact (norm_adjoint_apply_le (ι N) _).trans hz
  obtain ⟨p, hp, hpge⟩ := 𝔗.exists_test_finite hμ (𝔗.N5 n₀ hn₀) (hbound x hx hx0) (hle1 n₀ hx)
    (hbound y hy hy0) (hle1 n₀ hy) (𝔗.N4_tail n₀ hn₀ _) (hle1 N hx) (hle1 N hy)
    (hdist x hx0) (hdist y hy0)
  refine ⟨p, ?_⟩
  -- passage to `T`
  obtain ⟨hnorm, htr⟩ := hT.test_transfer hp
  have hδ : 0 ≤ Lconst (𝔗.t N) (𝔗.d N) * tauTail 𝔗.τ N :=
    mul_nonneg (Lconst_pos _ _).le (𝔗.tauTail_nonneg N)
  set δ := Lconst (𝔗.t N) (𝔗.d N) * tauTail 𝔗.τ N with hδdef
  have hsplit : ⟪y, aeval T p x⟫_ℂ = ⟪w, aeval (𝔗.t N) p v⟫_ℂ + (⟪y - ι N w, aeval T p x⟫_ℂ +
      ⟪ι N w, aeval T p (x - ι N v)⟫_ℂ + ⟪ι N w, aeval T p (ι N v) - ι N (aeval (𝔗.t N) p v)⟫_ℂ) := by
    rw [← (ι N).inner_map_map w, map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hPw : ‖ι N w‖ ≤ 1 := by rw [LinearIsometry.norm_map]; exact hle1 N hy
  have h1 : ‖⟪y - ι N w, aeval T p x⟫_ℂ‖ ≤ (1 + δ) * ‖y - ι N w‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [hx] using le_of_opNorm_le _ hnorm x) (norm_nonneg _)
  have h2 : ‖⟪ι N w, aeval T p (x - ι N v)⟫_ℂ‖ ≤ (1 + δ) * ‖x - ι N v‖ :=
    ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hPw)).trans
      (le_of_opNorm_le _ hnorm _)
  have h3 : ‖⟪ι N w, aeval T p (ι N v) - ι N (aeval (𝔗.t N) p v)⟫_ℂ‖ ≤ δ :=
    ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hPw)).trans
      ((htr v).trans (mul_le_of_le_one_right hδ (hle1 N hx)))
  have herr := (norm_add₃_le (a := ⟪y - ι N w, aeval T p x⟫_ℂ)
    (b := ⟪ι N w, aeval T p (x - ι N v)⟫_ℂ)
    (c := ⟪ι N w, aeval T p (ι N v) - ι N (aeval (𝔗.t N) p v)⟫_ℂ)).trans
      (add_le_add (add_le_add h1 h2) h3)
  have hre := (abs_le.1 ((Complex.abs_re_le_norm _).trans herr)).1
  rw [hsplit, Complex.add_re]
  linarith

/-- Every nonzero vector is cyclic for `T`. -/
theorem isCyclic_self (hT : 𝔗.IsLimit ι T) (hι : IsNEmbedding 𝔗 ι) {x : L2} (hx : x ≠ 0) :
    IsCyclic T x := by
  set M : Submodule ℂ L2 := Submodule.span ℂ (Set.range fun n : ℕ => (⇑T)^[n] x) with hM
  change Dense (M : Set L2)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  by_contra hy0
  have hunit : ∀ {z : L2}, z ≠ 0 → ‖((‖z‖ : ℂ))⁻¹ • z‖ = 1 := fun hz => by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  obtain ⟨p, hp⟩ := hT.exists_re_inner_pos hι (hunit hx) (hunit hy0)
  have hmem : aeval T p x ∈ M := by
    rw [aeval_eq_sum_range, sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_apply]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_⟩)
    change (⇑T)^[i] x = (T ^ i) x
    rw [iterate_eq_pow]
  have h0 : ⟪y, aeval T p x⟫_ℂ = 0 := by
    have := (Submodule.mem_orthogonal M y).1 hy _ hmem
    rw [← inner_conj_symm, this, map_zero]
  rw [map_smul, inner_smul_left, inner_smul_right, h0] at hp
  simp at hp

/-- **Theorem 3.2(b)**: every nonzero vector of `ℓ²` is cyclic for `T` and for `T*`. -/
theorem isCyclic (hT : 𝔗.IsLimit ι T) (hι : IsNEmbedding 𝔗 ι) {x : L2} (hx : x ≠ 0) :
    IsCyclic T x ∧ IsCyclic (adjoint T) x :=
  ⟨hT.isCyclic_self hι hx, isCyclic_adjoint (fun _ hz => hT.isCyclic_self hι hz) hx⟩

end NTower.IsLimit

end TwoSided
