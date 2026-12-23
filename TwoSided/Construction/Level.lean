/-
TwoSided/Construction/Level.lean — the data of a level in Section 6.1, the number `τ_{n+1}` of (6.1), the
targets `(q_n, σ_n)`, and the two kinds of steps in one form.

Paper labels: `subsec:construction` (Section 6.1), `eq:budget` (6.1), `tab:order` (Table 1),
`lem:istower` (Lemma 6.1), `one:cor:P` (Corollary 4.10), `one:prop:nrs` (Proposition 4.5),
`lem:seplevel` (Lemma 4.6), `one:prop:convform` (Proposition 5.9), `lem:convlevel` (Lemma 5.7),
`def:expconv` (Definition 5.1), `def:normtower` (Definition 3.1), `subsec:mainproof` (Section 6.2).

  Section 6.1. "The even levels will be the separation levels, and the odd levels the conversion levels. The
  pairs (q,σ) with q ∈ ℚ(i)[z], q(0) ≠ 0, and σ ∈ {1,−1} form a countable set. For every odd n choose such a pair
  (q_n,σ_n), in such a way that every pair is chosen for infinitely many n. Let δ_{n+1} = 2^{−n−4} (n ≥ 0); […]
  Start with (K_0,t_0,e_0) = (ℂ,0,1) and with the form β_0(a,b) = ab […].
  At the level n we are given the blocks (K_k,t_k,e_k), k ≤ n, with their dimensions d_k and the numbers L(t_k);
  a bilinear form β_n on K_n which is balanced for t_n; the numbers μ_{k+1} for the even k < n; and the numbers
  c_k and η_{k+1} for the odd k < n. Put μ̄_n = min({1} ∪ {μ_{k+1} : k < n, k even}), and let τ_{n+1} be the
  smallest of the numbers
     θ/2^{n+1},  2^{−n−1−k}/L(t_k),  2^{−n−1−kd_k}/d_k  (k ≤ n),
     2^{−n−1}η_{k+1}/(c_k e^{2c_k})  (k < n odd),  2^{−n−1}μ̄_n/(28 L(t_n)).                              (6.1)
  […]
  • If n is even, apply Corollary 4.10 to the block (K_n,t_n,e_n) and the form β_n, with τ = τ_{n+1} and
    δ = δ_{n+1}. […] let μ_{n+1} = μ and ν_{n+1} = 7L(t_n)τ_{n+1}. […]
  • If n is odd, apply Proposition 5.9 to the block (K_n,t_n,e_n) and the form β_n, with the target q_n, the
    sign σ_n, the tolerance η = τ_{n+1}, the integer c_0 = 1, and ε_3 = δ_{n+1}. […] let c_n = c,
    η_{n+1} = τ_{n+1}, and ν_{n+1} = 2L(t_n)τ_{n+1}. Finally let V_n = J, W_n^± = J*, and Φ_n(X) = JXJ* […]."

Lean. The numbers of the levels `k ≤ n` enter (6.1) only through `μ̄_n` and
  `M_n = min({2^{−k}/L(t_k), 2^{−kd_k}/d_k : k ≤ n} ∪ {η_{k+1}/(c_k e^{2c_k}) : k < n odd})`,
since (6.1) says `τ_{n+1} = 2^{−n−1} min{θ, M_n, μ̄_n/(28 L(t_n))}`. So a level is a `State`: the block with its
form, `μ̄_n` and `M_n`; and `State.tau` is (6.1). `State.nextSep` and `State.nextConv` compute `μ̄_{n+1}` and
`M_{n+1}`. `LStep` is one step, of either kind, with the operators `V_n, Φ_n, W_n^±`, the numbers `μ_{n+1}, c_n,
ν_{n+1}`, and what Definition 3.1 and Section 6.2 ask of them; `ofSep` and `ofConv` get it from `SepStep` and
`ConvStep`. In `ofConv`, (N1) and (N3) are proved from `J*J = I` and (X1), as in Lemma 5.7.
Differences from the paper: `DEVIATIONS.md`, TS-6.
-/
import TwoSided.Step.SepStep
import TwoSided.Conv.ConvStep
import TwoSided.Basic.Estimates
import TwoSided.Basic.Exp

open Polynomial ContinuousLinearMap NormedSpace Module
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

/-! ### The targets -/

/-- The pairs `(q, σ)` with `q ∈ ℚ(i)[z]`, `q(0) ≠ 0` and `σ ∈ {1,−1}`, as in `NTower.RichTargets`. -/
def TargetPairs : Set (ℂ[X] × ℤ) :=
  {x | (∀ k, ∃ a b : ℚ, x.1.coeff k = (a : ℂ) + (b : ℂ) * Complex.I) ∧ x.1.coeff 0 ≠ 0 ∧
    (x.2 = 1 ∨ x.2 = -1)}

theorem countable_TargetPairs : TargetPairs.Countable := by
  have hc : Countable ℚ[X] := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  refine (Set.countable_range fun x : (ℚ[X] × ℚ[X]) × ℤ =>
    ((x.1.1.map (algebraMap ℚ ℂ) + C Complex.I * x.1.2.map (algebraMap ℚ ℂ), x.2) : ℂ[X] × ℤ)).mono ?_
  rintro ⟨q, σ⟩ ⟨hq, -, -⟩
  choose a b hab using hq
  refine ⟨((∑ k ∈ Finset.range (q.natDegree + 1), monomial k (a k),
    ∑ k ∈ Finset.range (q.natDegree + 1), monomial k (b k)), σ), Prod.ext ?_ rfl⟩
  ext k
  simp only [coeff_add, coeff_map, coeff_C_mul, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with h
  · simp only [eq_ratCast]
    rw [hab k]; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem one_mem_TargetPairs : ((1, 1) : ℂ[X] × ℤ) ∈ TargetPairs := by
  refine ⟨fun k => ?_, by simp, Or.inl rfl⟩
  by_cases h : k = 0
  · exact ⟨1, 0, by simp [h]⟩
  · exact ⟨0, 0, by simp [coeff_one, h]⟩

/-- **The choice of the pairs `(q_n, σ_n)`**: every pair is chosen for infinitely many odd `n`. The pairs with
an even index are not used. -/
theorem exists_targets : ∃ x : ℕ → ℂ[X] × ℤ, (∀ n, x n ∈ TargetPairs) ∧
    ∀ y ∈ TargetPairs, ∀ N, ∃ n, N ≤ n ∧ ¬ Even n ∧ x n = y := by
  obtain ⟨f, hf⟩ := countable_TargetPairs.exists_eq_range ⟨_, one_mem_TargetPairs⟩
  refine ⟨fun n => f (Nat.unpair (n / 2)).1, fun n => by rw [hf]; exact ⟨_, rfl⟩, fun y hy N => ?_⟩
  rw [hf] at hy
  obtain ⟨k, rfl⟩ := hy
  refine ⟨2 * Nat.pair k N + 1, ?_, by simp, ?_⟩
  · have := Nat.right_le_pair k N
    omega
  · have h2 : (2 * Nat.pair k N + 1) / 2 = Nat.pair k N := by omega
    simp only [h2, Nat.unpair_pair]

/-! ### The data of a level, and (6.1) -/

/-- The constant `28 = 4 · 7` in the last number of (6.1). -/
def budgetConst : ℝ := 28

theorem le_budgetConst : 28 ≤ budgetConst := by norm_num [budgetConst]

/-- What the level `n` passes on: the block with its form, `μ̄_n`, and `M_n`. -/
structure State where
  A : FLevel
  μb : ℝ
  M : ℝ

/-- `L(t_n)`. -/
abbrev State.L (S : State) : ℝ := Lconst S.A.t S.A.d

theorem State.L_pos (S : State) : 0 < S.L := Lconst_pos _ _

/-- **(6.1)**: `τ_{n+1} = 2^{−n−1} min{θ, M_n, μ̄_n/(28 L(t_n))}`. -/
def State.tau (θ : ℝ) (n : ℕ) (S : State) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1) * min θ (min S.M (S.μb / (budgetConst * S.L)))

/-- `δ_{n+1} = 2^{−n−4}`. -/
def delta (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 4)

theorem delta_pos (n : ℕ) : 0 < delta n := by unfold delta; positivity

/-- The two numbers `2^{−n}/L(t_n)` and `2^{−nd_n}/d_n` which the level `n` adds to `M_n`. -/
def ownBound (n : ℕ) (A : FLevel) : ℝ :=
  min ((1 / 2 : ℝ) ^ n / Lconst A.t A.d) ((1 / 2 : ℝ) ^ (n * A.d) / A.d)

theorem FLevel.d_pos (A : FLevel) : (0 : ℝ) < A.d := by exact_mod_cast A.isBlock.1

theorem ownBound_pos (n : ℕ) (A : FLevel) : 0 < ownBound n A := by
  have h1 := A.d_pos
  have h2 := Lconst_pos A.t A.d
  unfold ownBound
  exact lt_min (by positivity) (by positivity)

/-- What holds at the level `n`: `‖t_n‖ ≤ θ(1 − 2^{−n})`; `0 < μ̄_n`; and `0 < M_n ≤ 2^{−n}/L(t_n), 2^{−nd_n}/d_n`. -/
structure State.Good (θ : ℝ) (n : ℕ) (S : State) : Prop where
  norm_t : ‖S.A.t‖ ≤ θ * (1 - (1 / 2 : ℝ) ^ n)
  μb_pos : 0 < S.μb
  M_pos : 0 < S.M
  M_own : S.M ≤ ownBound n S.A

section Tau

variable {θ : ℝ} {n : ℕ} {S : State}

theorem State.Good.tau_pos (hS : S.Good θ n) (hθ : 0 < θ) : 0 < S.tau θ n := by
  have h1 := hS.μb_pos
  have h2 := hS.M_pos
  have h3 := S.L_pos
  have h4 : 0 < budgetConst := by linarith [le_budgetConst]
  unfold State.tau
  have : 0 < min θ (min S.M (S.μb / (budgetConst * S.L))) :=
    lt_min hθ (lt_min h2 (by positivity))
  positivity

theorem State.tau_le_theta : S.tau θ n ≤ (1 / 2 : ℝ) ^ (n + 1) * θ :=
  mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

theorem State.tau_le_M : S.tau θ n ≤ (1 / 2 : ℝ) ^ (n + 1) * S.M :=
  mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)

/-- "`7L(t_n)τ_{n+1} ≤ 2^{−n−3}μ̄_n`", from the last number in (6.1). -/
theorem State.Good.seven_mul_tau_le (hS : S.Good θ n) :
    7 * S.L * S.tau θ n ≤ (1 / 2 : ℝ) ^ (n + 3) * S.μb := by
  have hL := S.L_pos
  have hc := le_budgetConst
  have hc0 : 0 < budgetConst := by linarith
  have h1 : S.tau θ n ≤ (1 / 2 : ℝ) ^ (n + 1) * (S.μb / (budgetConst * S.L)) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
  have h2 : 7 / budgetConst ≤ 1 / 4 := by rw [div_le_div_iff₀ hc0 (by norm_num)]; linarith
  have h3 : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * S.μb := mul_nonneg (by positivity) hS.μb_pos.le
  calc 7 * S.L * S.tau θ n
      ≤ 7 * S.L * ((1 / 2 : ℝ) ^ (n + 1) * (S.μb / (budgetConst * S.L))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 7 / budgetConst * ((1 / 2 : ℝ) ^ (n + 1) * S.μb) := by field_simp
    _ ≤ 1 / 4 * ((1 / 2 : ℝ) ^ (n + 1) * S.μb) := mul_le_mul_of_nonneg_right h2 h3
    _ = (1 / 2 : ℝ) ^ (n + 3) * S.μb := by rw [pow_succ _ (n + 2), pow_succ _ (n + 1)]; ring

/-- "`τ_{n+1} ≤ θ2^{−n−1} ≤ 1 − θ(1 − 2^{−n}) ≤ 1 − ‖t_n‖`". -/
theorem State.Good.tau_le_one_sub (hS : S.Good θ n) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    S.tau θ n ≤ 1 - ‖S.A.t‖ := by
  have h1 : S.tau θ n ≤ _ := State.tau_le_theta
  have h2 := hS.norm_t
  have h3 : 0 < (1 / 2 : ℝ) ^ n := by positivity
  rw [pow_succ] at h1
  nlinarith

theorem State.tau_le_one (hθ : 0 < θ) (hθ1 : θ ≤ 1) : S.tau θ n ≤ 1 :=
  State.tau_le_theta.trans
    ((mul_le_of_le_one_left hθ.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hθ1)

/-- "`‖t_{n+1}‖ ≤ θ(1 − 2^{−n}) + θ2^{−n−1} = θ(1 − 2^{−n−1})`". -/
theorem State.Good.norm_next (hS : S.Good θ n) {x : ℝ} (hx : x ≤ ‖S.A.t‖ + S.tau θ n) :
    x ≤ θ * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
  have h1 : S.tau θ n ≤ _ := State.tau_le_theta
  have h2 := hS.norm_t
  rw [pow_succ] at h1 ⊢
  linarith

theorem State.Good.norm_le_one (hS : S.Good θ n) (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ‖S.A.t‖ ≤ 1 := by
  have h := hS.norm_t
  have h3 : 0 < (1 / 2 : ℝ) ^ n := by positivity
  nlinarith

theorem State.Good.norm_lt_one (hS : S.Good θ n) (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ‖S.A.t‖ < 1 := by
  have h := hS.norm_t
  have h3 : 0 < (1 / 2 : ℝ) ^ n := by positivity
  nlinarith

end Tau

/-- The data after a separation level: `μ̄_{n+1} = min{μ̄_n, μ_{n+1}}`. -/
def State.nextSep (S : State) (n : ℕ) (B : FLevel) (μ : ℝ) : State where
  A := B
  μb := min S.μb μ
  M := min S.M (ownBound (n + 1) B)

/-- The data after a conversion level: `M_{n+1}` has the new number `η_{n+1}/(c_ne^{2c_n})`. -/
def State.nextConv (S : State) (n : ℕ) (B : FLevel) (η : ℝ) (c : ℕ) : State where
  A := B
  μb := S.μb
  M := min (min S.M (η / (c * Real.exp (2 * c)))) (ownBound (n + 1) B)

/-! ### One step -/

/-- **A step of the construction** from the level `n` with the data `S` to the level `n + 1` with the data
`S'`, with `τ = τ_{n+1}`, `δ = δ_{n+1}` and the pair `(q, σ) = (q_n, σ_n)`. The level is a separation level if `n` is
even, and a conversion level if `n` is odd; then `η_{n+1} = τ_{n+1}`. -/
structure LStep (q : ℂ[X]) (σ : ℤ) (n : ℕ) (τ δ : ℝ) (S S' : State) where
  V : S.A.K →ₗᵢ[ℂ] S'.A.K
  Φ : (S.A.K →L[ℂ] S.A.K) →⋆ₙₐ[ℂ] (S'.A.K →L[ℂ] S'.A.K)
  Wp : S'.A.K →L[ℂ] S.A.K
  Wm : S'.A.K →L[ℂ] S.A.K
  μ : ℝ
  ν : ℝ
  c : ℕ
  μ_pos : 0 < μ
  ν_pos : 0 < ν
  ν_le : ν ≤ 7 * S.L * τ
  c_pos : 1 ≤ c
  /-- `μ̄_n ≥ μ̄_{n+1}`, and `μ_{n+1} ≥ μ̄_{n+1}` at a separation level -/
  μb_le : S'.μb ≤ S.μb
  μb_le_μ : Even n → S'.μb ≤ μ
  /-- `M_n ≥ M_{n+1}`, and `η_{n+1}/(c_ne^{2c_n}) ≥ M_{n+1}` at a conversion level -/
  M_le : S'.M ≤ S.M
  M_le_conv : ¬ Even n → S'.M ≤ τ / (c * Real.exp (2 * c))
  dim_le : S.A.d ≤ S'.A.d
  dim_sep : Even n → 2 * S.A.d ≤ S'.A.d
  N1_inter : ∀ X : S.A.K →L[ℂ] S.A.K,
    Φ X ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L X
  N1_near : ‖S'.A.t - Φ S.A.t‖ ≤ τ
  N3_Wp : ∀ v, Wp (V v) = v
  N3_Wm : ∀ v, Wm (V v) = v
  N3_bessel : ∀ v, (‖Wp v‖ ^ 2 + ‖Wm v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  N4 : ∀ pp pm : ℂ[X], pp ∈ NTests S.A.t S.A.d → pm ∈ NTests S.A.t S.A.d →
    ∃ g ∈ NTests S'.A.t S'.A.d, ‖aeval S'.A.t g - (1 / 2 : ℂ) •
        (adjoint Wp ∘L aeval S.A.t pp ∘L Wp + adjoint Wm ∘L aeval S.A.t pm ∘L Wm)‖ ≤ ν
  N5 : Even n → ∀ v w : S'.A.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Wm v‖ → 1 / 2 ≤ ‖Wp w‖ →
    ∃ g ∈ NTests S'.A.t S'.A.d, μ ≤ (⟪w, aeval S'.A.t g v⟫_ℂ).re
  /-- (X1)–(X3) with `η = τ_{n+1}`; this gives the first two conditions of (N6) -/
  holdsX : ¬ Even n → HoldsX S.A.t S'.A.t V q σ c τ
  /-- the estimates for the forms, at a separation level … -/
  form_norm_sep : Even n → formNorm S'.A.β ≤ (1 + δ) * formNorm S.A.β
  form_compat_sep : Even n → ∀ a b : S.A.K,
    ‖S'.A.β (V a) (V b) - S.A.β a b‖ ≤ δ * formNorm S.A.β * ‖a‖ * ‖b‖
  /-- … and at a conversion level -/
  form_norm_conv : ¬ Even n → formNorm S'.A.β ≤ formNorm S.A.β + δ
  form_compat_conv : ¬ Even n → ∀ a b : S.A.K,
    ‖S'.A.β (V a) (V b) - S.A.β a b‖ ≤ (δ + τ / 2 * (formNorm S.A.β + δ)) * ‖a‖ * ‖b‖

/-- A separation level, from Corollary 4.10, Proposition 4.5 and Lemma 4.6; `ν_{n+1} = 7L(t_n)τ_{n+1}`. -/
def LStep.ofSep {S : State} {B : FLevel} {τ δ : ℝ} (s : SepStep S.A B τ δ) (hτ : 0 < τ) {n : ℕ}
    (hn : Even n) (q : ℂ[X]) (σ : ℤ) : LStep q σ n τ δ S (S.nextSep n B s.μ) where
  V := s.V
  Φ := s.Φ
  Wp := s.Wp
  Wm := s.Wm
  μ := s.μ
  ν := 7 * S.L * τ
  c := 1
  μ_pos := s.μ_pos
  ν_pos := mul_pos (mul_pos (by norm_num) S.L_pos) hτ
  ν_le := le_rfl
  c_pos := le_rfl
  μb_le := min_le_left _ _
  μb_le_μ := fun _ => min_le_right _ _
  M_le := min_le_left _ _
  M_le_conv := fun h => absurd hn h
  dim_le := by have := s.dim; change S.A.d ≤ B.d; omega
  dim_sep := fun _ => s.dim
  N1_inter := s.inter
  N1_near := s.near
  N3_Wp := s.N3_Wp
  N3_Wm := s.N3_Wm
  N3_bessel := s.N3_bessel
  N4 := s.N4
  N5 := fun _ => s.N5
  holdsX := fun h => absurd hn h
  form_norm_sep := fun _ => s.form_norm
  form_compat_sep := fun _ => s.form_compat
  form_norm_conv := fun h => absurd hn h
  form_compat_conv := fun h => absurd hn h

/-- (N3), second part, for `W^± = J*`: `½(‖J*v‖² + ‖J*v‖²) ≤ ‖v‖²`. -/
theorem adjoint_bessel {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (J : K →ₗᵢ[ℂ] E) (v : E) :
    (‖adjoint J.toContinuousLinearMap v‖ ^ 2 + ‖adjoint J.toContinuousLinearMap v‖ ^ 2) / 2 ≤
      ‖v‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_apply_le J v) 2
  linarith

/-- (N4), first sentence, with `W^± = J*`, so that `(W^±)* = J`. -/
theorem ConvStep.N4_adjoint {A B : FLevel} {q : ℂ[X]} {σ : ℤ} {η ε₃ : ℝ} {c₀ : ℕ}
    (s : ConvStep A B q σ η ε₃ c₀) (hB : ‖B.t‖ ≤ 1) (pp pm : ℂ[X]) (hp : pp ∈ NTests A.t A.d)
    (hm : pm ∈ NTests A.t A.d) :
    ∃ g ∈ NTests B.t B.d, ‖aeval B.t g - (1 / 2 : ℂ) •
        (adjoint (adjoint s.J.toContinuousLinearMap) ∘L aeval A.t pp ∘L
            adjoint s.J.toContinuousLinearMap +
          adjoint (adjoint s.J.toContinuousLinearMap) ∘L aeval A.t pm ∘L
            adjoint s.J.toContinuousLinearMap)‖ ≤ 2 * Lconst A.t A.d * η := by
  rw [adjoint_adjoint]
  exact s.N4 hB pp pm hp hm

/-- A conversion level, from Proposition 5.9 and Lemma 5.7; `ν_{n+1} = 2L(t_n)τ_{n+1}`, `V_n = J`, `W_n^± = J*`,
`Φ_n(X) = JXJ*`. (N1) and (N3) follow from `J*J = I` and (X1). -/
def LStep.ofConv {S : State} {B : FLevel} {q : ℂ[X]} {σ : ℤ} {τ δ : ℝ} (s : ConvStep S.A B q σ τ δ 1)
    (hτ : 0 < τ) (hB : ‖B.t‖ ≤ 1) {n : ℕ} (hn : ¬ Even n) :
    LStep q σ n τ δ S (S.nextConv n B τ s.c) where
  V := s.J
  Φ := conjHom s.J
  Wp := adjoint s.J.toContinuousLinearMap
  Wm := adjoint s.J.toContinuousLinearMap
  μ := 1
  ν := 2 * S.L * τ
  c := s.c
  μ_pos := one_pos
  ν_pos := mul_pos (mul_pos (by norm_num) S.L_pos) hτ
  ν_le := by have := mul_pos S.L_pos hτ; nlinarith
  c_pos := s.c_ge
  μb_le := le_rfl
  μb_le_μ := fun h => absurd h hn
  M_le := (min_le_left _ _).trans (min_le_left _ _)
  M_le_conv := fun _ => (min_le_left _ _).trans (min_le_right _ _)
  dim_le := by
    change S.A.d ≤ B.d
    rw [← S.A.isBlock.2.1, ← B.isBlock.2.1]
    exact LinearMap.finrank_le_finrank_of_injective (f := s.J.toLinearMap) s.J.injective
  dim_sep := fun h => absurd h hn
  N1_inter := conjHom_comp s.J
  N1_near := s.holdsX.X1
  N3_Wp := adjoint_apply_self_of_isometry s.J
  N3_Wm := adjoint_apply_self_of_isometry s.J
  N3_bessel := adjoint_bessel s.J
  N4 := s.N4_adjoint hB
  N5 := fun h => absurd h hn
  holdsX := fun _ => s.holdsX
  form_norm_sep := fun h => absurd h hn
  form_compat_sep := fun h => absurd h hn
  form_norm_conv := fun _ => s.form_norm
  form_compat_conv := fun _ => s.form_compat

end TwoSided
