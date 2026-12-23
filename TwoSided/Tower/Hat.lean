/-
TwoSided/Tower/Hat.lean — the extension `X ↦ X̂` of the operators on `K_n` to `ℓ²`, and the operators `t̂_n`.

Paper labels: `subsec:tower` (Section 3.2), `subsec:limit` (Section 3.3), `thm:normtower` (Theorem 3.2),
`eq:Phi` (3.6), `eq:amp` (3.7), `eq:amp-n` (3.8), `eq:hat` (3.5), `eq:tw-iota` (3.4), `def:normtower` (Definition 3.1).

  Section 3.2. "Every *-homomorphism Φ is a contraction."                       (`norm_starHom_apply_le`)

  Proof of Theorem 3.2(a). "For levels n ≤ m let Φ_{m,n} = Φ_{m−1} ∘ ⋯ ∘ Φ_n (the identity if m = n). This is a
  *-homomorphism from 𝓑(K_n) to 𝓑(K_m), hence a contraction, and by (N1) and induction on m,
     Φ_{m,n}(X)V_{m,n} = V_{m,n}X  (X ∈ 𝓑(K_n)).                               (3.6)   (`NTower.Phimn_Vmn`)
  The operators X̂. … the operators ι_mΦ_{m,n}(X)ι_m*, m ≥ n, whose norms are at most ‖X‖, converge on the
  dense subspace ⋃_k ι_kK_k, and therefore strongly on ℓ², to an operator X̂ with
     ‖X̂‖ ≤ ‖X‖,  X̂ι_k = ι_kΦ_{k,n}(X) (k ≥ n).        (3.7)   (`IsNEmbedding.norm_hat_le`, `.hat_iota`)
  The map X ↦ X̂ is linear. It is multiplicative … And (X*)^ = (X̂)* … In particular Î_n, where I_n is the
  identity operator on K_n, is an orthogonal projection, … By (3.7) with k = n,
     X̂ι_n = ι_nX  (X ∈ 𝓑(K_n)).                                    (3.8)   (`IsNEmbedding.hat_iota_self`)
  The operators t̂_n. Let t̂_n be the operator X̂ for X = t_n. Then ‖t̂_n‖ ≤ ‖t_n‖ ≤ 1. For j ≥ 1 the power
  t̂_n^j is the operator X̂ for X = t_n^j; in particular t̂_n^{d_n} = 0. Let h be an entire function. …
     h(t̂_n) = h(0)(I − Î_n) + (h(t_n))^.                (`aeval_starHom`, `exp_starHom`)
  The first term vanishes on the range of the projection Î_n and maps its orthogonal complement into itself,
  and the second term does the same with the two subspaces exchanged. Hence
  ‖h(t̂_n)‖ ≤ max{|h(0)|, ‖h(t_n)‖}, by (3.7). This maximum is ‖h(t_n)‖: since t_n is nilpotent, there is a
  vector u ≠ 0 in K_n with t_nu = 0, and then h(t_n)u = h(0)u. By (3.8), Î_nι_n = ι_n and
  h(t̂_n)ι_n = ι_nh(t_n), which also shows that ‖h(t̂_n)‖ ≥ ‖h(t_n)‖. …"             (`IsNEmbedding.isHat`)
     h(t̂_n)ι_n = ι_nh(t_n),  h(t̂_n)*ι_n = ι_nh(t_n)*,  ‖h(t̂_n)‖ = ‖h(t_n)‖.                          (3.5)

  "Let X ∈ 𝓑(K_n) and X' = Φ_n(X) ∈ 𝓑(K_{n+1}). … X̂ = X̂'"                       (`IsNEmbedding.hat_succ`)

`X ↦ X̂` is `IsNEmbedding.hat hι n`, a `*`-homomorphism `𝓑(K_n) → 𝓑(ℓ²)`; `t̂_n` is `hι.hat n (𝔗.t n)`. The formula for
`h(t̂_n)` is proved for polynomials and for `h(z) = e^{sz}`, and for every `*`-homomorphism in place of `X ↦ X̂`.
-/
import TwoSided.Tower.Embed
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

open Polynomial Filter Topology ContinuousLinearMap NormedSpace
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

/-! ### Functions of `Φ(A)` for a `*`-homomorphism `Φ` -/

section StarHom

variable {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (Φ : (K →L[ℂ] K) →⋆ₙₐ[ℂ] (E →L[ℂ] E))

/-- **Every `*`-homomorphism is a contraction** (Section 3.2). -/
theorem norm_starHom_apply_le (X : K →L[ℂ] K) : ‖Φ X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le Φ X

/-- `Φ(A)^{j+1} = Φ(A^{j+1})`. -/
theorem starHom_pow_succ (A : K →L[ℂ] K) (j : ℕ) : Φ A ^ (j + 1) = Φ (A ^ (j + 1)) := by
  induction j with
  | zero => rw [zero_add, pow_one, pow_one]
  | succ j ih => rw [pow_succ, ih, pow_succ A (j + 1), map_mul]

/-- `p(Φ(A)) = p(0)(I − Φ(I)) + Φ(p(A))`. -/
theorem aeval_starHom (A : K →L[ℂ] K) (p : ℂ[X]) :
    aeval (Φ A) p = p.coeff 0 • (1 - Φ 1) + Φ (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, coeff_add, add_smul]; abel
  | monomial j a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
    cases j with
    | zero => rw [pow_zero, pow_zero, coeff_monomial_same, ← smul_add, sub_add_cancel]
    | succ j =>
      rw [starHom_pow_succ, coeff_monomial_of_ne _ (Nat.succ_ne_zero j).symm, zero_smul, zero_add]

/-- `e^{Φ(A)} = (I − Φ(I)) + Φ(e^A)`. -/
theorem exp_starHom (A : K →L[ℂ] K) : exp (Φ A) = (1 - Φ 1) + Φ (exp A) := by
  have hc : Continuous Φ :=
    AddMonoidHomClass.continuous_of_bound Φ 1 fun X => by
      rw [one_mul]; exact norm_starHom_apply_le Φ X
  have h1 : HasSum (fun n : ℕ => Φ (((n.factorial : ℂ)⁻¹) • A ^ n)) (Φ (exp A)) :=
    (hasSum_exp A).map Φ hc
  have h2 : HasSum (fun n : ℕ => if n = 0 then (1 - Φ 1 : E →L[ℂ] E) else 0) (1 - Φ 1) :=
    hasSum_ite_eq 0 _
  refine (hasSum_exp (Φ A)).unique ((h2.add h1).congr_fun fun n => ?_)
  cases n with
  | zero => simp
  | succ n => rw [ite_eq_right (Nat.succ_ne_zero n), zero_add, map_smul, starHom_pow_succ]

/-- `‖c(I − Φ(I)) + Φ(Y)‖ ≤ max{|c|, ‖Y‖}`: the two terms live on orthogonal subspaces. -/
theorem norm_smul_add_starHom_le (c : ℂ) (Y : K →L[ℂ] K) {M : ℝ} (hc : ‖c‖ ≤ M) (hY : ‖Y‖ ≤ M) :
    ‖c • (1 - Φ 1) + Φ Y‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hc
  have hP : adjoint (Φ 1) = Φ 1 := by rw [← star_eq_adjoint, ← map_star, star_one]
  have h1Y (x : E) : Φ 1 (Φ Y x) = Φ Y x := by
    have := congrArg (fun S : E →L[ℂ] E => S x) (map_mul Φ 1 Y)
    rw [one_mul] at this; exact this.symm
  have hY1 (x : E) : Φ Y (Φ 1 x) = Φ Y x := by
    have := congrArg (fun S : E →L[ℂ] E => S x) (map_mul Φ Y 1)
    rw [mul_one] at this; exact this.symm
  have h11 (x : E) : Φ 1 (Φ 1 x) = Φ 1 x := by
    have := congrArg (fun S : E →L[ℂ] E => S x) (map_mul Φ 1 1)
    rw [one_mul] at this; exact this.symm
  refine opNorm_le_bound _ hM fun x => ?_
  -- `⟪(I − P)y, Pz⟫ = 0`
  have horth (y z : E) : ⟪y - Φ 1 y, Φ 1 z⟫_ℂ = 0 := by
    rw [← adjoint_inner_left, hP, map_sub, h11, sub_self, inner_zero_left]
  have hx : ‖x‖ ^ 2 = ‖x - Φ 1 x‖ ^ 2 + ‖Φ 1 x‖ ^ 2 := by
    have := norm_add_pow_two (𝕜 := ℂ) (x - Φ 1 x) (Φ 1 x)
    rw [horth, sub_add_cancel] at this; simpa using this
  have hz : ‖(c • (1 - Φ 1) + Φ Y) x‖ ^ 2 = ‖c • (x - Φ 1 x)‖ ^ 2 + ‖Φ Y x‖ ^ 2 := by
    have := norm_add_pow_two (𝕜 := ℂ) (c • (x - Φ 1 x)) (Φ Y x)
    rw [← h1Y x, inner_smul_left, horth, h1Y x] at this
    simpa using this
  have h3 : ‖c • (x - Φ 1 x)‖ ≤ M * ‖x - Φ 1 x‖ := by rw [norm_smul]; gcongr
  have h4 : ‖Φ Y x‖ ≤ M * ‖Φ 1 x‖ := by
    rw [← hY1]
    exact le_of_opNorm_le _ ((norm_starHom_apply_le Φ Y).trans hY) _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hz, mul_pow, hx, mul_add, ← mul_pow, ← mul_pow]
  gcongr

end StarHom

/-! ### The composites `Φ_{m,n}` -/

namespace NTower

variable (𝔗 : NTower)

/-- `Φ_{m,n} = Φ_{m−1} ∘ ⋯ ∘ Φ_n`, for `n ≤ m`. -/
def Phimn {n m : ℕ} (h : n ≤ m) : (𝔗.K n →L[ℂ] 𝔗.K n) →⋆ₙₐ[ℂ] (𝔗.K m →L[ℂ] 𝔗.K m) :=
  Nat.leRec (motive := fun m _ => (𝔗.K n →L[ℂ] 𝔗.K n) →⋆ₙₐ[ℂ] (𝔗.K m →L[ℂ] 𝔗.K m))
    (NonUnitalStarAlgHom.id ℂ _) (fun m _ F => (𝔗.Φ m).comp F) h

@[simp] theorem Phimn_self {n : ℕ} (X : 𝔗.K n →L[ℂ] 𝔗.K n) : 𝔗.Phimn (le_refl n) X = X := by
  rw [Phimn, Nat.leRec_self]; rfl

theorem Phimn_succ {n m : ℕ} (h : n ≤ m) (X : 𝔗.K n →L[ℂ] 𝔗.K n) :
    𝔗.Phimn (Nat.le_succ_of_le h) X = 𝔗.Φ m (𝔗.Phimn h X) := by
  rw [Phimn, Nat.leRec_succ]; rfl

/-- `Φ_{k,n} = Φ_{k,m} ∘ Φ_{m,n}`. -/
theorem Phimn_Phimn {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (X : 𝔗.K n →L[ℂ] 𝔗.K n) :
    𝔗.Phimn h' (𝔗.Phimn h X) = 𝔗.Phimn (h.trans h') X := by
  induction k, h' using Nat.le_induction with
  | base => rw [Phimn_self]
  | succ k hk ih => rw [Phimn_succ _ hk, ih, ← Phimn_succ]

/-- **(3.6)**: `Φ_{m,n}(X)V_{m,n} = V_{m,n}X`. -/
theorem Phimn_Vmn {n m : ℕ} (h : n ≤ m) (X : 𝔗.K n →L[ℂ] 𝔗.K n) (v : 𝔗.K n) :
    𝔗.Phimn h X (𝔗.Vmn h v) = 𝔗.Vmn h (X v) := by
  induction m, h using Nat.le_induction with
  | base => rw [Phimn_self, Vmn_self, Vmn_self]
  | succ m hm ih =>
    rw [Phimn_succ _ hm, Vmn_succ _ hm, Vmn_succ _ hm, ← ih]
    exact congrArg (fun S : 𝔗.K m →L[ℂ] 𝔗.K (m + 1) => S (𝔗.Vmn hm v))
      (𝔗.N1_inter m (𝔗.Phimn hm X))

/-- "Since `t_n` is nilpotent, there is a vector `u ≠ 0` in `K_n` with `t_nu = 0`." -/
theorem exists_ker (n : ℕ) : ∃ u : 𝔗.K n, u ≠ 0 ∧ 𝔗.t n u = 0 := by
  by_contra hcon
  push Not at hcon
  have he : 𝔗.e n ≠ 0 := norm_ne_zero_iff.1 (by rw [𝔗.e_norm]; exact one_ne_zero)
  have h (k : ℕ) : (𝔗.t n ^ k) (𝔗.e n) ≠ 0 := by
    induction k with
    | zero => simpa using he
    | succ k ih => intro h0; rw [pow_succ'] at h0; exact hcon _ ih h0
  exact h (𝔗.d n) (by rw [(𝔗.isBlock n).2.2.1]; rfl)

end NTower

/-! ### The operators `X̂` -/

namespace IsNEmbedding

variable {𝔗 : NTower} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} (hι : IsNEmbedding 𝔗 ι)

include hι

/-- `ι_mΦ_{m,n}(X)ι_m* ι_kw = ι_kΦ_{k,n}(X)w` for `n ≤ k ≤ m`: it does not depend on `m`. -/
theorem conj_Phimn_iota {n k m : ℕ} (hnk : n ≤ k) (hkm : k ≤ m) (X : 𝔗.K n →L[ℂ] 𝔗.K n)
    (w : 𝔗.K k) : conjHom (ι m) (𝔗.Phimn (hnk.trans hkm) X) (ι k w) = ι k (𝔗.Phimn hnk X w) := by
  change ι m (𝔗.Phimn _ X (adjoint (ι m).toContinuousLinearMap (ι k w))) = _
  rw [hι.adjoint_iota hkm, ← 𝔗.Phimn_Phimn hnk hkm, 𝔗.Phimn_Vmn, hι.iota_Vmn]

/-- **(3.7), existence**: there is an operator `X̂` on `ℓ²` with `X̂ι_k = ι_kΦ_{k,n}(X)` for `k ≥ n`. -/
theorem exists_hat (n : ℕ) (X : 𝔗.K n →L[ℂ] 𝔗.K n) :
    ∃ Y : L2 →L[ℂ] L2, ∀ k (hk : n ≤ k) (w : 𝔗.K k), Y (ι k w) = ι k (𝔗.Phimn hk X w) := by
  let A : ℕ → L2 →L[ℂ] L2 := fun m => conjHom (ι (n + m)) (𝔗.Phimn (Nat.le_add_right n m) X)
  have hC (m : ℕ) : ‖A m‖ ≤ ‖X‖ := (norm_conjHom_le _ _).trans (norm_starHom_apply_le _ _)
  have hev (k : ℕ) (hk : n ≤ k) (w : 𝔗.K k) :
      (fun _ => ι k (𝔗.Phimn hk X w)) =ᶠ[atTop] fun m => A m (ι k w) := by
    filter_upwards [eventually_ge_atTop k] with m hm
    exact (hι.conj_Phimn_iota hk (hm.trans (Nat.le_add_left m n)) X w).symm
  obtain ⟨Y, hY⟩ := exists_strong_limit hC (hι.dense_ge n) (by
    rintro _ ⟨k, hk, w, rfl⟩
    exact (tendsto_const_nhds.congr' (hev k hk w)).cauchySeq)
  exact ⟨Y, fun k hk w => tendsto_nhds_unique (hY _) (tendsto_const_nhds.congr' (hev k hk w))⟩

/-- **The `*`-homomorphism `X ↦ X̂`** from `𝓑(K_n)` to `𝓑(ℓ²)`. -/
def hat (n : ℕ) : (𝔗.K n →L[ℂ] 𝔗.K n) →⋆ₙₐ[ℂ] (L2 →L[ℂ] L2) where
  toFun X := (hι.exists_hat n X).choose
  map_smul' c X := hι.clm_ext n fun k hk w => by
    rw [(hι.exists_hat n _).choose_spec k hk]
    change _ = c • (hι.exists_hat n X).choose (ι k w)
    rw [(hι.exists_hat n X).choose_spec k hk, map_smul, _root_.smul_apply, map_smul]
  map_zero' := hι.clm_ext n fun k hk w => by
    rw [(hι.exists_hat n _).choose_spec k hk, map_zero, _root_.zero_apply, _root_.zero_apply,
      map_zero]
  map_add' X Y := hι.clm_ext n fun k hk w => by
    rw [(hι.exists_hat n _).choose_spec k hk, _root_.add_apply,
      (hι.exists_hat n X).choose_spec k hk, (hι.exists_hat n Y).choose_spec k hk, map_add,
      _root_.add_apply, map_add]
  map_mul' X Y := hι.clm_ext n fun k hk w => by
    rw [(hι.exists_hat n _).choose_spec k hk, map_mul]
    change _ = (hι.exists_hat n X).choose ((hι.exists_hat n Y).choose (ι k w))
    rw [(hι.exists_hat n Y).choose_spec k hk, (hι.exists_hat n X).choose_spec k hk]
    rfl
  map_star' X := by
    refine (eq_adjoint_iff _ _).2 fun x y => ?_
    -- both sides are continuous in `x` and `y`, and agree on `ι_kK_k`
    have h1 (k : ℕ) (hk : n ≤ k) (w w' : 𝔗.K k) :
        ⟪(hι.exists_hat n (star X)).choose (ι k w), ι k w'⟫_ℂ =
          ⟪ι k w, (hι.exists_hat n X).choose (ι k w')⟫_ℂ := by
      rw [(hι.exists_hat n _).choose_spec k hk, (hι.exists_hat n _).choose_spec k hk,
        LinearIsometry.inner_map_map, LinearIsometry.inner_map_map, map_star, star_eq_adjoint,
        adjoint_inner_left]
    refine (hι.dense_ge n).induction (P := fun x => ⟪(hι.exists_hat n (star X)).choose x, y⟫_ℂ =
      ⟪x, (hι.exists_hat n X).choose y⟫_ℂ) ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
    rintro _ ⟨k, hk, w, rfl⟩
    refine (hι.dense_ge n).induction (P := fun y =>
      ⟪(hι.exists_hat n (star X)).choose (ι k w), y⟫_ℂ =
        ⟪ι k w, (hι.exists_hat n X).choose y⟫_ℂ) ?_ (isClosed_eq (by fun_prop) (by fun_prop)) y
    rintro _ ⟨m, hm, w', rfl⟩
    have hw := hι.iota_Vmn (le_max_left k m) w
    have hw' := hι.iota_Vmn (le_max_right k m) w'
    rw [← hw, ← hw']
    exact h1 _ (hk.trans (le_max_left _ _)) _ _

/-- **(3.7)**: `X̂ι_k = ι_kΦ_{k,n}(X)` for `k ≥ n`. -/
theorem hat_iota {n k : ℕ} (hk : n ≤ k) (X : 𝔗.K n →L[ℂ] 𝔗.K n) (w : 𝔗.K k) :
    hι.hat n X (ι k w) = ι k (𝔗.Phimn hk X w) :=
  (hι.exists_hat n X).choose_spec k hk w

/-- **(3.8)**: `X̂ι_n = ι_nX`. -/
theorem hat_iota_self (n : ℕ) (X : 𝔗.K n →L[ℂ] 𝔗.K n) (w : 𝔗.K n) :
    hι.hat n X (ι n w) = ι n (X w) := by
  rw [hι.hat_iota (le_refl n), 𝔗.Phimn_self]

/-- **(3.7)**: `‖X̂‖ ≤ ‖X‖`. -/
theorem norm_hat_le (n : ℕ) (X : 𝔗.K n →L[ℂ] 𝔗.K n) : ‖hι.hat n X‖ ≤ ‖X‖ :=
  norm_starHom_apply_le _ X

/-- `X̂` is also the extension of `Φ_n(X)`. -/
theorem hat_succ (n : ℕ) (X : 𝔗.K n →L[ℂ] 𝔗.K n) : hι.hat (n + 1) (𝔗.Φ n X) = hι.hat n X := by
  refine hι.clm_ext (n + 1) fun k hk w => ?_
  have h1 : 𝔗.Φ n X = 𝔗.Phimn (Nat.le_succ n) X := by
    rw [𝔗.Phimn_succ (le_refl n), 𝔗.Phimn_self]
  rw [hι.hat_iota hk, hι.hat_iota ((Nat.le_succ n).trans hk), h1, 𝔗.Phimn_Phimn]

/-- `(c(I − Î_n) + Ŷ)ι_n = ι_nY`; for `Y = h(t_n)` and `c = h(0)` this is (3.5), first equation. -/
theorem smul_add_hat_comp (n : ℕ) (c : ℂ) (Y : 𝔗.K n →L[ℂ] 𝔗.K n) :
    (c • (1 - hι.hat n 1) + hι.hat n Y) ∘L (ι n).toContinuousLinearMap =
      (ι n).toContinuousLinearMap ∘L Y := by
  ext1 w
  change c • (ι n w - hι.hat n 1 (ι n w)) + hι.hat n Y (ι n w) = ι n (Y w)
  rw [hι.hat_iota_self, hι.hat_iota_self]
  simp

/-- `(c(I − Î_n) + Ŷ)*ι_n = ι_nY*`: (3.5), second equation. -/
theorem adjoint_smul_add_hat_comp (n : ℕ) (c : ℂ) (Y : 𝔗.K n →L[ℂ] 𝔗.K n) :
    adjoint (c • (1 - hι.hat n 1) + hι.hat n Y) ∘L (ι n).toContinuousLinearMap =
      (ι n).toContinuousLinearMap ∘L adjoint Y := by
  have h : adjoint (c • (1 - hι.hat n 1) + hι.hat n Y) =
      star c • (1 - hι.hat n 1) + hι.hat n (star Y) := by
    rw [← star_eq_adjoint, star_add, star_smul, star_sub, star_one, ← map_star, ← map_star,
      star_one]
  rw [h, hι.smul_add_hat_comp, star_eq_adjoint]

/-- `‖c(I − Î_n) + Ŷ‖ = ‖Y‖` if `Yu = cu` for some `u ≠ 0`: (3.5), third equation. -/
theorem norm_smul_add_hat (n : ℕ) {c : ℂ} {Y : 𝔗.K n →L[ℂ] 𝔗.K n} {u : 𝔗.K n} (hu : u ≠ 0)
    (hY : Y u = c • u) : ‖c • (1 - hι.hat n 1) + hι.hat n Y‖ = ‖Y‖ := by
  refine le_antisymm (norm_smul_add_starHom_le _ c Y ?_ le_rfl) ?_
  · have h := Y.le_opNorm u
    rw [hY, norm_smul] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.2 hu)
  · refine opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    have h := congrArg (fun S : 𝔗.K n →L[ℂ] L2 => S w) (hι.smul_add_hat_comp n c Y)
    change (c • (1 - hι.hat n 1) + hι.hat n Y) (ι n w) = ι n (Y w) at h
    rw [← (ι n).norm_map (Y w), ← h, ← (ι n).norm_map w]
    exact le_opNorm _ _

/-- **Theorem 3.2(a), the operators `t̂_n`**: `t̂_n^{d_n} = 0`, `‖t̂_n‖ ≤ 1` and (3.5); `‖T − t̂_n‖ ≤ τ̃_n` is the
hypothesis. -/
theorem isHat {T : L2 →L[ℂ] L2} {n : ℕ} (hT : ‖T - hι.hat n (𝔗.t n)‖ ≤ tauTail 𝔗.τ n) :
    𝔗.IsHat ι T n (hι.hat n (𝔗.t n)) := by
  obtain ⟨u, hu, htu⟩ := 𝔗.exists_ker n
  -- the two cases of `h(t_n)u = h(0)u`
  have hp (p : ℂ[X]) : aeval (𝔗.t n) p u = p.coeff 0 • u := by
    have h : (toSpanSingleton ℂ u) ∘L (0 : ℂ →L[ℂ] ℂ) = 𝔗.t n ∘L toSpanSingleton ℂ u := by
      ext; simp [htu]
    have := congrArg (fun S : ℂ →L[ℂ] 𝔗.K n => S 1) (comp_aeval_eq h p)
    rw [← coeff_zero_eq_aeval_zero'] at this
    simpa [Algebra.algebraMap_eq_smul_one] using this.symm
  have he (s : ℂ) : exp (s • 𝔗.t n) u = (1 : ℂ) • u := by
    have h : (toSpanSingleton ℂ u) ∘L (0 : ℂ →L[ℂ] ℂ) =
        (s • 𝔗.t n) ∘L toSpanSingleton ℂ u := by
      ext; simp [htu]
    have := apply_exp_eq h 1
    simpa using this.symm
  have hexp (s : ℂ) : exp (s • hι.hat n (𝔗.t n)) =
      (1 : ℂ) • (1 - hι.hat n 1) + hι.hat n (exp (s • 𝔗.t n)) := by
    rw [← map_smul, exp_starHom, one_smul]
  exact
    { pow_eq_zero := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (𝔗.isBlock n).1
        rw [hk, starHom_pow_succ, ← hk, (𝔗.isBlock n).2.2.1, map_zero]
      norm_le := (hι.norm_hat_le n _).trans (𝔗.t_norm n)
      near := hT
      aeval_fwd := fun p => by rw [aeval_starHom, hι.smul_add_hat_comp]
      aeval_adj := fun p => by rw [aeval_starHom, hι.adjoint_smul_add_hat_comp]
      aeval_norm := fun p => by rw [aeval_starHom, hι.norm_smul_add_hat n hu (hp p)]
      exp_fwd := fun s => by rw [hexp, hι.smul_add_hat_comp]
      exp_adj := fun s => by rw [hexp, hι.adjoint_smul_add_hat_comp]
      exp_norm := fun s => by rw [hexp, hι.norm_smul_add_hat n hu (he s)] }

end IsNEmbedding

end TwoSided
