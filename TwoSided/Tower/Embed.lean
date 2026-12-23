/-
TwoSided/Tower/Embed.lean — the isometries `V_{m,n}` and the embeddings `ι_n : K_n → ℓ²`.

Paper labels: `subsec:limit` (Section 3.3), `eq:tw-iota` (3.4), `def:normtower` (Definition 3.1).

  Section 3.3. "For levels n ≤ m let V_{m,n} = V_{m−1}⋯V_n : K_n → K_m, V_{n,n} = I; these are isometries. …
  Let (b_j)_{j≥1} be the standard orthonormal basis of ℓ², and let ι_0 be a unitary from K_0 onto span{b_1}.
  Given an isometry ι_n : K_n → ℓ² with range span{b_1,…,b_{d_n}}, define ι_{n+1} on V_nK_n by
  ι_{n+1}V_nv = ι_nv, and on K_{n+1} ⊖ V_nK_n, a space of dimension d_{n+1} − d_n, as any unitary onto
  span{b_{d_n+1},…,b_{d_{n+1}}}. The two parts of ι_{n+1} are isometric and have orthogonal ranges, so ι_{n+1}
  is an isometry. This gives isometries ι_n : K_n → ℓ² with
     ι_{n+1}V_n = ι_n,  ι_mV_{m,n} = ι_n (n ≤ m),  ι_nK_n = span{b_1,…,b_{d_n}}.                       (3.4)
                                                  (`NTower.exists_embedding`, `IsNEmbedding.iota_Vmn`)
  Since ι_m*ι_m = I, it follows that ι_m*ι_n = V_{m,n} for n ≤ m.             (`IsNEmbedding.adjoint_iota`)
  Let P_n = ι_nι_n* be the orthogonal projection of ℓ² onto ι_nK_n. The subspaces ι_nK_n increase with n and,
  by (N2), their union is the space of finitely supported sequences. Hence ⋃_n ι_nK_n is dense in ℓ², and
  P_n → I strongly."                       (`IsNEmbedding.dense_iUnion`, `IsNEmbedding.tendsto_proj`)

Route. As in the first paper's file `InvSubset/IH/Tower/Embed.lean`: orthonormal bases `b^n` of `K_n`, indexed by `Fin d_n`, are
chosen recursively with `V_n b^n_j = b^{n+1}_j` for `j < d_n`, and `ι_n b^n_j = unitVec j`. The statements in the
namespace `IsNEmbedding` hold for all isometries `ι_n` with (3.4).
-/
import TwoSided.Tower.Defs
import TwoSided.Basic.Exp
import InvSubset.IH.Tower.Limit

open Filter Topology Module ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

namespace NTower

variable (𝔗 : NTower)

theorem finrank_K (n : ℕ) : finrank ℂ (𝔗.K n) = 𝔗.d n := (𝔗.isBlock n).2.1

/-- "Since `V_n` is an isometry, `d_{n+1} ≥ d_n`." -/
theorem d_le_succ (n : ℕ) : 𝔗.d n ≤ 𝔗.d (n + 1) := by
  rw [← 𝔗.finrank_K, ← 𝔗.finrank_K]
  exact LinearMap.finrank_le_finrank_of_injective (f := (𝔗.V n).toLinearMap) (𝔗.V n).injective

/-! ### The isometries `V_{m,n}` -/

/-- `V_{m,n} = V_{m−1} ⋯ V_n : K_n → K_m`, for `n ≤ m`. -/
def Vmn {n m : ℕ} (h : n ≤ m) : 𝔗.K n →ₗᵢ[ℂ] 𝔗.K m :=
  Nat.leRec (motive := fun m _ => 𝔗.K n →ₗᵢ[ℂ] 𝔗.K m) LinearIsometry.id
    (fun m _ J => (𝔗.V m).comp J) h

@[simp] theorem Vmn_self {n : ℕ} (v : 𝔗.K n) : 𝔗.Vmn (le_refl n) v = v := by
  rw [Vmn, Nat.leRec_self]; rfl

/-- `V_{m+1,n} = V_m V_{m,n}`. -/
theorem Vmn_succ {n m : ℕ} (h : n ≤ m) (v : 𝔗.K n) :
    𝔗.Vmn (Nat.le_succ_of_le h) v = 𝔗.V m (𝔗.Vmn h v) := by
  rw [Vmn, Nat.leRec_succ]; rfl

/-- `V_{k,m} V_{m,n} = V_{k,n}`. -/
theorem Vmn_Vmn {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (v : 𝔗.K n) :
    𝔗.Vmn h' (𝔗.Vmn h v) = 𝔗.Vmn (h.trans h') v := by
  induction k, h' using Nat.le_induction with
  | base => rw [Vmn_self]
  | succ k hk ih => rw [Vmn_succ _ hk, ih, ← Vmn_succ]

/-! ### The embeddings exist -/

/-- One step: an orthonormal basis of `K_n` extends, through `V_n`, to one of `K_{n+1}`. -/
theorem exists_basis_succ (n : ℕ) (b : OrthonormalBasis (Fin (𝔗.d n)) ℂ (𝔗.K n)) :
    ∃ b' : OrthonormalBasis (Fin (𝔗.d (n + 1))) ℂ (𝔗.K (n + 1)),
      ∀ j : Fin (𝔗.d n), b' (Fin.castLE (𝔗.d_le_succ n) j) = 𝔗.V n (b j) := by
  classical
  let v : Fin (𝔗.d (n + 1)) → 𝔗.K (n + 1) := fun i =>
    if h : (i : ℕ) < 𝔗.d n then 𝔗.V n (b ⟨i, h⟩) else 0
  let s : Set (Fin (𝔗.d (n + 1))) := {i | (i : ℕ) < 𝔗.d n}
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    have h1 := b.orthonormal.comp_linearIsometry (𝔗.V n)
    have h2 := h1.comp (fun i : s => (⟨((i : Fin (𝔗.d (n + 1))) : ℕ), i.2⟩ : Fin (𝔗.d n)))
      (fun i j hij => by
        have := congrArg Fin.val hij
        exact Subtype.ext (Fin.ext this))
    convert h2 using 1
    ext1 i
    have hi : ((i : Fin (𝔗.d (n + 1))) : ℕ) < 𝔗.d n := i.2
    simp [v, hi]
  obtain ⟨b', hb'⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin, 𝔗.finrank_K])
  refine ⟨b', fun j => ?_⟩
  rw [hb' _ (show Fin.castLE (𝔗.d_le_succ n) j ∈ s from j.2)]
  simp [v]

/-- The compatible orthonormal bases. -/
def onb : ∀ n, OrthonormalBasis (Fin (𝔗.d n)) ℂ (𝔗.K n)
  | 0 => (stdOrthonormalBasis ℂ (𝔗.K 0)).reindex (finCongr (𝔗.finrank_K 0))
  | n + 1 => (𝔗.exists_basis_succ n (onb n)).choose

theorem V_onb (n : ℕ) (j : Fin (𝔗.d n)) :
    𝔗.V n (𝔗.onb n j) = 𝔗.onb (n + 1) (Fin.castLE (𝔗.d_le_succ n) j) :=
  ((𝔗.exists_basis_succ n (𝔗.onb n)).choose_spec j).symm

/-- `ι_n` as a linear map: `ι_n b^n_j = unitVec j`. -/
def iotaLin (n : ℕ) : 𝔗.K n →ₗ[ℂ] L2 :=
  (𝔗.onb n).toBasis.constr ℂ fun j : Fin (𝔗.d n) => unitVec j

theorem iotaLin_onb (n : ℕ) (j : Fin (𝔗.d n)) : 𝔗.iotaLin n (𝔗.onb n j) = unitVec j := by
  have := (𝔗.onb n).toBasis.constr_basis ℂ (fun j : Fin (𝔗.d n) => unitVec j) j
  rwa [OrthonormalBasis.coe_toBasis] at this

/-- The isometry `ι_n : K_n → ℓ²`. -/
def iota (n : ℕ) : 𝔗.K n →ₗᵢ[ℂ] L2 :=
  (𝔗.iotaLin n).isometryOfOrthonormal (v := (𝔗.onb n).toBasis)
    (by rw [OrthonormalBasis.coe_toBasis]; exact (𝔗.onb n).orthonormal)
    (by
      have h : (𝔗.iotaLin n) ∘ (𝔗.onb n).toBasis = fun j : Fin (𝔗.d n) => unitVec j := by
        ext1 j
        rw [Function.comp_apply, OrthonormalBasis.coe_toBasis, 𝔗.iotaLin_onb]
      rw [h]
      exact orthonormal_unitVec.comp _ Fin.val_injective)

theorem iota_onb (n : ℕ) (j : Fin (𝔗.d n)) : 𝔗.iota n (𝔗.onb n j) = unitVec j :=
  𝔗.iotaLin_onb n j

theorem isNEmbedding_iota : IsNEmbedding 𝔗 𝔗.iota := by
  refine ⟨fun n v => ?_, fun n => ?_⟩
  · have h : (𝔗.iota (n + 1)).toLinearMap ∘ₗ (𝔗.V n).toLinearMap = (𝔗.iota n).toLinearMap := by
      refine (𝔗.onb n).toBasis.ext fun j => ?_
      rw [OrthonormalBasis.coe_toBasis]
      change 𝔗.iota (n + 1) (𝔗.V n (𝔗.onb n j)) = 𝔗.iota n (𝔗.onb n j)
      rw [𝔗.V_onb, 𝔗.iota_onb, 𝔗.iota_onb]
      rfl
    exact LinearMap.congr_fun h v
  · rw [LinearMap.range_eq_map, ← (𝔗.onb n).toBasis.span_eq, Submodule.map_span, ← Set.range_comp]
    congr 2
    ext1 j
    rw [Function.comp_apply, OrthonormalBasis.coe_toBasis]
    exact 𝔗.iota_onb n j

/-- **(3.4), existence**: every tower of norm type has isometries `ι_n` with `ι_{n+1}V_n = ι_n` and
`ι_nK_n = span{b_1, …, b_{d_n}}`. -/
theorem exists_embedding : ∃ ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2, IsNEmbedding 𝔗 ι :=
  ⟨𝔗.iota, 𝔗.isNEmbedding_iota⟩

end NTower

/-! ### Consequences of (3.4), for any embeddings -/

namespace IsNEmbedding

variable {𝔗 : NTower} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} (h : IsNEmbedding 𝔗 ι)

include h

/-- (3.4), second equation: `ι_mV_{m,n} = ι_n` for `n ≤ m`. -/
theorem iota_Vmn {n m : ℕ} (hnm : n ≤ m) (v : 𝔗.K n) : ι m (𝔗.Vmn hnm v) = ι n v := by
  induction m, hnm using Nat.le_induction with
  | base => rw [NTower.Vmn_self]
  | succ m hm ih => rw [NTower.Vmn_succ _ hm, h.1, ih]

/-- `ι_m*ι_n = V_{m,n}` for `n ≤ m`. -/
theorem adjoint_iota {n m : ℕ} (hnm : n ≤ m) (v : 𝔗.K n) :
    adjoint (ι m).toContinuousLinearMap (ι n v) = 𝔗.Vmn hnm v := by
  rw [← h.iota_Vmn hnm, adjoint_apply_self_of_isometry]

/-- "The subspaces `ι_nK_n` increase with `n`." -/
theorem range_mono : Monotone fun n => Set.range (ι n) := by
  rintro n m hnm _ ⟨v, rfl⟩
  exact ⟨𝔗.Vmn hnm v, h.iota_Vmn hnm v⟩

/-- **`⋃_n ι_nK_n` is dense in `ℓ²`.** -/
theorem dense_iUnion : Dense (⋃ n, Set.range (ι n)) := by
  -- finitely supported sequences lie in the union
  have hmem : ∀ (x : L2) (N : ℕ), ∑ j ∈ Finset.range N, lp.single 2 j (x j) ∈
      ⋃ n, Set.range (ι n) := by
    intro x N
    obtain ⟨n, hn⟩ := (𝔗.N2_d.eventually_ge_atTop N).exists
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    have : ∑ j ∈ Finset.range N, lp.single 2 j (x j) ∈ LinearMap.range (ι n).toLinearMap := by
      rw [h.2 n]
      refine Submodule.sum_mem _ fun j hj => ?_
      have hj' : j < 𝔗.d n := (Finset.mem_range.1 hj).trans_le hn
      have : lp.single (E := fun _ : ℕ => ℂ) 2 j (x j) = x j • unitVec j := by
        rw [unitVec, ← lp.single_smul, smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj'⟩, rfl⟩)
    exact this
  intro x
  have hx : HasSum (fun j => lp.single 2 j (x j)) x := lp.hasSum_single (by norm_num) x
  exact mem_closure_of_tendsto hx.tendsto_sum_nat (Eventually.of_forall (hmem x))

/-- For every `n`, already the union of the `ι_kK_k` with `k ≥ n` is dense. -/
theorem dense_ge (n : ℕ) : Dense {x : L2 | ∃ k, n ≤ k ∧ ∃ w, ι k w = x} := by
  refine h.dense_iUnion.mono ?_
  intro x hx
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
  exact ⟨max n m, le_max_left _ _, h.range_mono (le_max_right n m) hm⟩

/-- Two operators on `ℓ²` that agree on `ι_kK_k` for all `k ≥ n` are equal. -/
theorem clm_ext (n : ℕ) {A B : L2 →L[ℂ] L2} (hAB : ∀ k, n ≤ k → ∀ w, A (ι k w) = B (ι k w)) :
    A = B := by
  refine DFunLike.coe_injective (Continuous.ext_on (h.dense_ge n) A.continuous B.continuous ?_)
  rintro _ ⟨k, hk, w, rfl⟩
  exact hAB k hk w

/-- **`P_n = ι_nι_n* → I` strongly.** -/
theorem tendsto_proj (x : L2) :
    Tendsto (fun n => ι n (adjoint (ι n).toContinuousLinearMap x)) atTop (𝓝 x) := by
  have hC (n : ℕ) (y : L2) : ‖ι n (adjoint (ι n).toContinuousLinearMap y)‖ ≤ ‖y‖ := by
    rw [LinearIsometry.norm_map]; exact norm_adjoint_apply_le _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (h.dense_iUnion x) (ε / 2) (half_pos hε)
  obtain ⟨m, v, rfl⟩ := Set.mem_iUnion.1 hy
  refine ⟨m, fun n hn => ?_⟩
  have h1 : ι n (adjoint (ι n).toContinuousLinearMap (ι m v)) = ι m v := by
    rw [h.adjoint_iota hn, h.iota_Vmn]
  have h2 : ι n (adjoint (ι n).toContinuousLinearMap x) - x =
      ι n (adjoint (ι n).toContinuousLinearMap (x - ι m v)) - (x - ι m v) := by
    rw [map_sub, map_sub, h1]; abel
  rw [dist_eq_norm] at hxy ⊢
  rw [h2]
  refine (norm_sub_le _ _).trans_lt ?_
  linarith [hC n (x - ι m v)]

end IsNEmbedding

end TwoSided
