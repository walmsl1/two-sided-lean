/-
TwoSided/Tower/Defs.lean — towers of norm type, and what Theorem 3.2(a) and (c) say of their limit.

Paper labels: `def:normtower` (Definition 3.1), `eq:tw-iota` (3.4), `thm:normtower` (Theorem 3.2),
`eq:hat` (3.5), `subsec:limit` (Section 3.3), `subsec:construction` (Section 6.1),
`subsec:blocks` (Section 2.1), `thm:main` (Theorem 1.1).

  Definition 3.1. "A tower of norm type consists of blocks (K_n,t_n,e_n) of dimensions d_n, one for every
  level n ≥ 0, with (K_0,t_0,e_0) = (ℂ,0,1) and ‖t_n‖ ≤ 1; isometries V_n : K_n → K_{n+1}; *-homomorphisms
  Φ_n : 𝓑(K_n) → 𝓑(K_{n+1}); operators W_n^± : K_{n+1} → K_n; numbers τ_{n+1} > 0 with Σ_{j≥1} τ_j ≤ 1, and
  ν_{n+1} > 0; an infinite set of levels, the separation levels, with numbers μ_{n+1} > 0 for the separation
  levels n; and, for the other levels, the conversion levels, polynomials q_n, signs σ_n ∈ {1,−1}, integers
  c_n ≥ 1, and numbers η_{n+1} > 0; such that, with 𝒯_n = 𝒯(K_n,t_n) and τ̃_n = Σ_{j>n} τ_j, the following
  hold for every n ≥ 0.
  (N1) Φ_n(X)V_n = V_nX for every X ∈ 𝓑(K_n), and ‖t_{n+1} − Φ_n(t_n)‖ ≤ τ_{n+1}.
  (N2) d_n → ∞ as n → ∞, and L(t_n)τ̃_n → 0.
  (N3) W_n^± V_n = I, and ½(‖W_n⁺v‖² + ‖W_n⁻v‖²) ≤ ‖v‖² for v ∈ K_{n+1}.
  (N4) For all p₊,p₋ ∈ 𝒯_n there is g ∈ 𝒯_{n+1} with
       ‖g(t_{n+1}) − ½ Σ_± (W_n^±)* p_±(t_n) W_n^±‖ ≤ ν_{n+1}.
       Moreover Σ_{j ≥ n₀+2} ν_j ≤ μ_{n₀+1}/4 for every separation level n₀.
  (N5) If n is a separation level and v,w ∈ K_{n+1} satisfy ‖v‖,‖w‖ ≤ 2 and ‖W_n⁻v‖,‖W_n⁺w‖ ≥ ½, then there
       is g ∈ 𝒯_{n+1} with Re⟨g(t_{n+1})v, w⟩ ≥ μ_{n+1}.
  (N6) If n is a conversion level, then
       max{‖e^{σ_nc_nt_{n+1}}V_n − V_nq_n(t_n)‖, ‖(e^{σ_nc_nt_{n+1}})*V_n − V_nq_n(t_n)*‖} ≤ η_{n+1},
       ‖e^{σ_nc_nt_{n+1}}‖ ≤ max{1,‖q_n(t_n)‖} + η_{n+1},   c_n e^{2c_n} τ̃_{n+1} ≤ η_{n+1},
       and η_{n+1} → 0 as n → ∞ through the conversion levels."                                (`NTower`)

  (3.4) "ι_{n+1}V_n = ι_n, …, ι_nK_n = span{b_1,…,b_{d_n}}."                              (`IsNEmbedding`)

  Theorem 3.2. "(a) The operators ι_nt_nι_n* converge in the strong-* topology to an operator T on ℓ² with
  ‖T‖ ≤ 1, the limit operator of the tower. For every n there is an operator t̂_n on ℓ² with
       t̂_n^{d_n} = 0,  ‖t̂_n‖ ≤ 1,  ‖T − t̂_n‖ ≤ τ̃_n,
  and such that for every entire function h
       h(t̂_n)ι_n = ι_nh(t_n),  h(t̂_n)*ι_n = ι_nh(t_n)*,  ‖h(t̂_n)‖ = ‖h(t_n)‖.                       (3.5)
  In particular T is a limit in norm of nilpotent operators, and ‖T^{d_n}‖ ≤ d_nτ̃_n."
                                                              (`NTower.IsHat`, `NTower.IsLimit`)
  "(c) If n is a conversion level and E_n = e^{σ_nc_nT} − q_n(T), then
       max{‖E_nι_n‖, ‖E_n*ι_n‖} ≤ 2η_{n+1} + |q_n'|₁τ̃_n,
       ‖e^{σ_nc_nT}‖ ≤ max{1,‖q_n(T)‖} + 2η_{n+1} + |q_n'|₁τ̃_n."                    (`NTower.ConvBound`)
  "(d) Suppose that for every q ∈ ℚ(i)[z] with q(0) ≠ 0 and each σ ∈ {1,−1} there are infinitely many
  conversion levels n with (q_n,σ_n) = (q,σ). …"                                   (`NTower.RichTargets`)
-/
import TwoSided.Common

open Polynomial ContinuousLinearMap NormedSpace Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

/-- `τ̃_n = Σ_{j > n} τ_j`. -/
def tauTail (τ : ℕ → ℝ) (n : ℕ) : ℝ := ∑' j, τ (n + 1 + j)

/-- **Definition 3.1: a tower of norm type.** `τ (n+1)`, `ν (n+1)`, `μ (n+1)`, `η (n+1)` are the paper's
numbers with these indices; their values at `0` mean nothing. `sep n` says that `n` is a separation level. The
paper's `μ_{n+1}` exists only at the separation levels, and `q_n`, `σ_n`, `c_n`, `η_{n+1}` only at the conversion
levels; here they are total functions, and the conditions speak of them only at the right levels. -/
structure NTower where
  K : ℕ → Type
  [nacg : ∀ n, NormedAddCommGroup (K n)]
  [ips : ∀ n, InnerProductSpace ℂ (K n)]
  [fd : ∀ n, FiniteDimensional ℂ (K n)]
  d : ℕ → ℕ
  t : ∀ n, K n →L[ℂ] K n
  e : ∀ n, K n
  /-- `(K_n, t_n, e_n)` is a block of dimension `d_n` … -/
  isBlock : ∀ n, IsBlock (t n) (e n) (d n)
  /-- … with a unit cyclic vector (Section 2.1) -/
  e_norm : ∀ n, ‖e n‖ = 1
  /-- `(K₀, t₀, e₀) = (ℂ, 0, 1)`, up to an isometry -/
  d_zero : d 0 = 1
  t_zero : t 0 = 0
  t_norm : ∀ n, ‖t n‖ ≤ 1
  V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)
  /-- A `*`-homomorphism; it need not map the identity to the identity. -/
  Φ : ∀ n, (K n →L[ℂ] K n) →⋆ₙₐ[ℂ] (K (n + 1) →L[ℂ] K (n + 1))
  Wp : ∀ n, K (n + 1) →L[ℂ] K n
  Wm : ∀ n, K (n + 1) →L[ℂ] K n
  τ : ℕ → ℝ
  ν : ℕ → ℝ
  μ : ℕ → ℝ
  η : ℕ → ℝ
  sep : ℕ → Prop
  q : ℕ → ℂ[X]
  σ : ℕ → ℤ
  c : ℕ → ℕ
  τ_pos : ∀ n, 0 < τ (n + 1)
  τ_summable : Summable fun j => τ (j + 1)
  τ_sum : ∑' j, τ (j + 1) ≤ 1
  ν_pos : ∀ n, 0 < ν (n + 1)
  sep_infinite : ∀ N, ∃ n, N ≤ n ∧ sep n
  μ_pos : ∀ n, sep n → 0 < μ (n + 1)
  σ_sign : ∀ n, ¬ sep n → σ n = 1 ∨ σ n = -1
  c_pos : ∀ n, ¬ sep n → 1 ≤ c n
  η_pos : ∀ n, ¬ sep n → 0 < η (n + 1)
  /-- (N1), first part -/
  N1_inter : ∀ n (X : K n →L[ℂ] K n),
    Φ n X ∘L (V n).toContinuousLinearMap = (V n).toContinuousLinearMap ∘L X
  /-- (N1), second part -/
  N1_near : ∀ n, ‖t (n + 1) - Φ n (t n)‖ ≤ τ (n + 1)
  /-- (N2) -/
  N2_d : Tendsto d atTop atTop
  N2_L : Tendsto (fun n => Lconst (t n) (d n) * tauTail τ n) atTop (𝓝 0)
  /-- (N3) -/
  N3_Wp : ∀ n (v : K n), Wp n (V n v) = v
  N3_Wm : ∀ n (v : K n), Wm n (V n v) = v
  N3_bessel : ∀ n (v : K (n + 1)), (‖Wp n v‖ ^ 2 + ‖Wm n v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  /-- (N4), first sentence -/
  N4 : ∀ n (pp pm : ℂ[X]), pp ∈ NTests (t n) (d n) → pm ∈ NTests (t n) (d n) →
    ∃ g ∈ NTests (t (n + 1)) (d (n + 1)),
      ‖aeval (t (n + 1)) g - (1 / 2 : ℂ) •
          (adjoint (Wp n) ∘L aeval (t n) pp ∘L Wp n +
            adjoint (Wm n) ∘L aeval (t n) pm ∘L Wm n)‖ ≤ ν (n + 1)
  /-- (N4), second sentence, as partial sums -/
  N4_tail : ∀ n₀, sep n₀ → ∀ N, ∑ j ∈ Finset.Ico (n₀ + 2) N, ν j ≤ μ (n₀ + 1) / 4
  /-- (N5). The paper's inner product is linear in the first variable, Mathlib's in the second. -/
  N5 : ∀ n, sep n → ∀ v w : K (n + 1), ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Wm n v‖ → 1 / 2 ≤ ‖Wp n w‖ →
    ∃ g ∈ NTests (t (n + 1)) (d (n + 1)), μ (n + 1) ≤ (⟪w, aeval (t (n + 1)) g v⟫_ℂ).re
  /-- (N6), first line, first norm -/
  N6_fwd : ∀ n, ¬ sep n →
    ‖exp (((σ n * c n : ℤ) : ℂ) • t (n + 1)) ∘L (V n).toContinuousLinearMap -
        (V n).toContinuousLinearMap ∘L aeval (t n) (q n)‖ ≤ η (n + 1)
  /-- (N6), first line, second norm -/
  N6_adj : ∀ n, ¬ sep n →
    ‖adjoint (exp (((σ n * c n : ℤ) : ℂ) • t (n + 1))) ∘L (V n).toContinuousLinearMap -
        (V n).toContinuousLinearMap ∘L adjoint (aeval (t n) (q n))‖ ≤ η (n + 1)
  /-- (N6), second line -/
  N6_norm : ∀ n, ¬ sep n →
    ‖exp (((σ n * c n : ℤ) : ℂ) • t (n + 1))‖ ≤ max 1 ‖aeval (t n) (q n)‖ + η (n + 1)
  N6_tail : ∀ n, ¬ sep n → c n * Real.exp (2 * c n) * tauTail τ (n + 1) ≤ η (n + 1)
  /-- (N6), last line: `η_{n+1} → 0` through the conversion levels -/
  N6_tendsto : ∀ ε > 0, ∃ N, ∀ n ≥ N, ¬ sep n → η (n + 1) < ε

attribute [instance] NTower.nacg NTower.ips NTower.fd

/-- (3.4): isometries `ι_n : K_n → ℓ²` with `ι_{n+1}V_n = ι_n` and `ι_nK_n = span{b_1, …, b_{d_n}}`. -/
def IsNEmbedding (𝔗 : NTower) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2) : Prop :=
  (∀ n (v : 𝔗.K n), ι (n + 1) (𝔗.V n v) = ι n v) ∧
    ∀ n, LinearMap.range (ι n).toLinearMap =
      Submodule.span ℂ (Set.range fun j : Fin (𝔗.d n) => unitVec j)

/-- Theorem 3.2(a) for one level: `R` has the properties of `t̂_n`. (3.5) is stated for the polynomials
and for the functions `h(z) = e^{sz}`, `s ∈ ℂ`; no other entire function occurs in the proof of Theorem 1.1. -/
structure NTower.IsHat (𝔗 : NTower) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2) (T : L2 →L[ℂ] L2) (n : ℕ)
    (R : L2 →L[ℂ] L2) : Prop where
  pow_eq_zero : R ^ 𝔗.d n = 0
  norm_le : ‖R‖ ≤ 1
  near : ‖T - R‖ ≤ tauTail 𝔗.τ n
  /-- (3.5) for a polynomial -/
  aeval_fwd : ∀ p : ℂ[X], aeval R p ∘L (ι n).toContinuousLinearMap =
    (ι n).toContinuousLinearMap ∘L aeval (𝔗.t n) p
  aeval_adj : ∀ p : ℂ[X], adjoint (aeval R p) ∘L (ι n).toContinuousLinearMap =
    (ι n).toContinuousLinearMap ∘L adjoint (aeval (𝔗.t n) p)
  aeval_norm : ∀ p : ℂ[X], ‖aeval R p‖ = ‖aeval (𝔗.t n) p‖
  /-- (3.5) for `h(z) = e^{sz}` -/
  exp_fwd : ∀ s : ℂ, exp (s • R) ∘L (ι n).toContinuousLinearMap =
    (ι n).toContinuousLinearMap ∘L exp (s • 𝔗.t n)
  exp_adj : ∀ s : ℂ, adjoint (exp (s • R)) ∘L (ι n).toContinuousLinearMap =
    (ι n).toContinuousLinearMap ∘L adjoint (exp (s • 𝔗.t n))
  exp_norm : ∀ s : ℂ, ‖exp (s • R)‖ = ‖exp (s • 𝔗.t n)‖

/-- **Theorem 3.2(a)**: `T` is the limit operator of the tower, with the operators `t̂_n`. That there is
such a `T` is `NTower.exists_isLimit` in `TwoSided/Tower/Limit.lean`; the proofs of (b) and (d) take `IsLimit` as a hypothesis. -/
structure NTower.IsLimit (𝔗 : NTower) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2) (T : L2 →L[ℂ] L2) : Prop where
  /-- `ι_nt_nι_n* → T` strongly … -/
  tendsto : ∀ x, Tendsto
    (fun n => ι n (𝔗.t n (adjoint (ι n).toContinuousLinearMap x))) atTop (𝓝 (T x))
  /-- … and `(ι_nt_nι_n*)* = ι_nt_n*ι_n* → T*` strongly -/
  tendsto_adj : ∀ x, Tendsto
    (fun n => ι n (adjoint (𝔗.t n) (adjoint (ι n).toContinuousLinearMap x))) atTop (𝓝 (adjoint T x))
  norm_le : ‖T‖ ≤ 1
  exists_hat : ∀ n, ∃ R : L2 →L[ℂ] L2, 𝔗.IsHat ι T n R

/-- **Theorem 3.2(c)**: the estimates for `E_n = e^{σ_nc_nT} − q_n(T)` at every conversion level `n`. -/
structure NTower.ConvBound (𝔗 : NTower) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2) (T : L2 →L[ℂ] L2) : Prop where
  fwd : ∀ n, ¬ 𝔗.sep n →
    ‖(exp (((𝔗.σ n * 𝔗.c n : ℤ) : ℂ) • T) - aeval T (𝔗.q n)) ∘L (ι n).toContinuousLinearMap‖ ≤
      2 * 𝔗.η (n + 1) + l1 (derivative (𝔗.q n)) * tauTail 𝔗.τ n
  adj : ∀ n, ¬ 𝔗.sep n →
    ‖adjoint (exp (((𝔗.σ n * 𝔗.c n : ℤ) : ℂ) • T) - aeval T (𝔗.q n)) ∘L
        (ι n).toContinuousLinearMap‖ ≤
      2 * 𝔗.η (n + 1) + l1 (derivative (𝔗.q n)) * tauTail 𝔗.τ n
  norm_le : ∀ n, ¬ 𝔗.sep n →
    ‖exp (((𝔗.σ n * 𝔗.c n : ℤ) : ℂ) • T)‖ ≤
      max 1 ‖aeval T (𝔗.q n)‖ + 2 * 𝔗.η (n + 1) + l1 (derivative (𝔗.q n)) * tauTail 𝔗.τ n

/-- **The hypothesis of Theorem 3.2(d)**: every pair `(q, σ)` with `q ∈ ℚ(i)[z]`, `q(0) ≠ 0`, `σ ∈ {1,−1}` is
`(q_n, σ_n)` for infinitely many conversion levels `n`. -/
def NTower.RichTargets (𝔗 : NTower) : Prop :=
  ∀ q : ℂ[X], (∀ k, ∃ a b : ℚ, q.coeff k = (a : ℂ) + (b : ℂ) * Complex.I) → q.coeff 0 ≠ 0 →
    ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∀ N, ∃ n, N ≤ n ∧ ¬ 𝔗.sep n ∧ 𝔗.q n = q ∧ 𝔗.σ n = σ

end TwoSided
