/-
TwoSided/Tower/Hypercyclic.lean — Theorem 3.2(d): every nonzero vector is hypercyclic for `e^T`, `e^{−T}` and
their adjoints.

Paper labels: `thm:normtower` (Theorem 3.2(d)), `eq:strong` (3.11), `eq:tw-iota` (3.4),
`def:normtower` (Definition 3.1), `subsec:convlevels` (Section 3.5).

  Theorem 3.2. "(d) Suppose that for every q ∈ ℚ(i)[z] with q(0) ≠ 0 and each σ ∈ {1,−1} there are infinitely
  many conversion levels n with (q_n,σ_n) = (q,σ). Then every nonzero vector of ℓ² is hypercyclic for e^T, for
  e^{−T}, for (e^T)*, and for (e^{−T})*."                                 (`NTower.IsLimit.isHypercyclic`)

  Proof. "Fix q ∈ ℚ(i)[z] with q(0) ≠ 0 and σ ∈ {1,−1}. We show first that q(T) is a limit of powers of e^{σT}
  in the strong-* topology. … Let n_1 < n_2 < ⋯ be the conversion levels n with (q_n,σ_n) = (q,σ) …; for these j
  part (c) gives
     max{‖E_{n_j}x‖, ‖E_{n_j}*x‖} ≤ (2η_{n_j+1} + |q'|₁τ̃_{n_j})‖x‖,   E_{n_j} = e^{σc_{n_j}T} − q(T).
  The right-hand side tends to 0 …                                       (`NTower.RichTargets.exists_level`)
     e^{σc_{n_j}T} → q(T) in the strong-* topology as j → ∞.                                        (3.11)
  Now let x ∈ ℓ² be nonzero, and let O and O_* be the closures of the orbits of x under e^{σT} and under
  (e^{σT})*. … (3.11) gives q(T)x ∈ O and q(T)*x ∈ O_*, for every q ∈ ℚ(i)[z] with q(0) ≠ 0.
                                                          (`NTower.IsLimit.aeval_mem_closure_orbit`)
  Every polynomial p is a limit, in the norm |·|₁, of such polynomials q: approximate the coefficients of p,
  including the constant one, by nonzero numbers in ℚ+iℚ.                   (`exists_mem_QiTargets₀_near`)
  For such q, ‖q(T)*−p(T)*‖ = ‖q(T)−p(T)‖ ≤ |q−p|₁, because ‖T‖ ≤ 1. As O and O_* are closed, it follows that
  p(T)x ∈ O and p(T)*x ∈ O_* for every polynomial p.                          (`aeval_mem_of_QiTargets₀`)
  By part (b), x is cyclic for T and for T*; and the operators p(T)*, p ∈ ℂ[z], are the polynomials in T*. Hence
  O = O_* = ℓ²."

The hypotheses are Theorem 3.2(a) (`𝔗.IsLimit ι T`) and 3.2(c) (`𝔗.ConvBound ι T`).
Route. (3.11) is not stated: `mem_closure_orbit_of_approx` of the first paper gives its consequence, `q(T)x ∈ O`,
from the two estimates of (c). It is used with `S = e^{σT}`, so that `S^c = e^{σcT}`, and `Q = q(T)`, and with their
adjoints.
-/
import TwoSided.Tower.Cyclic

open Polynomial Filter Topology ContinuousLinearMap NormedSpace

noncomputable section

namespace TwoSided

open InvSubset

/-! ### The targets -/

/-- The targets of Theorem 3.2(d): the polynomials `q ∈ ℚ(i)[z]` with `q(0) ≠ 0`, in the form of
`NTower.RichTargets`. -/
def QiTargets₀ : Set ℂ[X] :=
  {q | (∀ k, ∃ a b : ℚ, q.coeff k = (a : ℂ) + (b : ℂ) * Complex.I) ∧ q.coeff 0 ≠ 0}

/-- `q ↦ conjPoly q` maps the set of targets into itself. -/
theorem conjPoly_mem_QiTargets₀ {q : ℂ[X]} (hq : q ∈ QiTargets₀) : conjPoly q ∈ QiTargets₀ := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨a, b, h⟩ := hq.1 k
    exact ⟨a, -b, by simp [conjPoly, coeff_map, h]⟩
  · rw [conjPoly, coeff_map]
    exact (_root_.map_ne_zero _).2 hq.2

/-- The nonzero numbers in `ℚ + iℚ` are dense in `ℂ`. -/
theorem exists_gaussian_ne_zero_near (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℚ, (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 ∧ ‖(a : ℂ) + (b : ℂ) * Complex.I - z‖ < δ := by
  have hU : (Metric.ball z δ ∩ {0}ᶜ).Nonempty :=
    (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _ Metric.isOpen_ball
      ⟨z, Metric.mem_ball_self hδ⟩
  obtain ⟨⟨a, b⟩, h1, h2⟩ :=
    dense_gaussian.exists_mem_open (Metric.isOpen_ball.inter isOpen_compl_singleton) hU
  exact ⟨a, b, h2, by rwa [Metric.mem_ball, dist_eq_norm] at h1⟩

/-- "Every polynomial `p` is a limit, in the norm `|·|₁`, of such polynomials `q`." -/
theorem exists_mem_QiTargets₀_near (p : ℂ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ QiTargets₀, l1 (q - p) < ε := by
  set m := p.natDegree + 1 with hm
  have hm0 : (0 : ℝ) < m := by rw [hm]; positivity
  choose a b h0 hab using fun j : ℕ => exists_gaussian_ne_zero_near (p.coeff j) (div_pos hε hm0)
  set q : ℂ[X] := ∑ j ∈ Finset.range m, monomial j ((a j : ℂ) + (b j : ℂ) * Complex.I) with hq
  have hcoeff : ∀ j, q.coeff j = if j < m then (a j : ℂ) + (b j : ℂ) * Complex.I else 0 := by
    intro j
    rw [hq, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  refine ⟨q, ⟨fun k => ?_, ?_⟩, ?_⟩
  · rw [hcoeff]
    split_ifs
    · exact ⟨a k, b k, rfl⟩
    · exact ⟨0, 0, by simp⟩
  · rw [hcoeff, ite_eq_left (by omega)]
    exact h0 0
  · have hdeg : (q - p).natDegree < m := by
      refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_)
      rw [coeff_sub, hcoeff, ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt hj, sub_zero]
    rw [Gadget.l1_eq_sum_range_of_lt _ hdeg]
    calc ∑ j ∈ Finset.range m, ‖(q - p).coeff j‖ < ∑ _j ∈ Finset.range m, ε / m := by
          refine Finset.sum_lt_sum_of_nonempty ⟨0, by simp [hm]⟩ fun j hj => ?_
          rw [coeff_sub, hcoeff, ite_eq_left (Finset.mem_range.1 hj)]
          exact hab j
      _ = ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp

/-- If `‖A‖ ≤ 1` and a closed set `O` contains `q(A)x` for every target `q`, then it contains `p(A)x` for every
polynomial `p`. -/
theorem aeval_mem_of_QiTargets₀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) {x : H} {O : Set H} (hO : IsClosed O)
    (h : ∀ q ∈ QiTargets₀, aeval A q x ∈ O) (p : ℂ[X]) : aeval A p x ∈ O := by
  rw [← hO.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq, hl⟩ := exists_mem_QiTargets₀_near p (show 0 < ε / (‖x‖ + 1) by positivity)
  refine ⟨_, h q hq, ?_⟩
  have h1 : ‖aeval A (q - p)‖ ≤ l1 (q - p) := by
    have := norm_aeval_le_l1_mul_max A (le_refl (q - p).natDegree)
    rwa [max_eq_left hA, one_pow, mul_one] at this
  rw [dist_comm, dist_eq_norm]
  calc ‖aeval A q x - aeval A p x‖ = ‖aeval A (q - p) x‖ := by rw [map_sub]; rfl
    _ ≤ l1 (q - p) * ‖x‖ := le_of_opNorm_le _ h1 x
    _ ≤ l1 (q - p) * (‖x‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ((norm_nonneg _).trans h1)
    _ < ε / (‖x‖ + 1) * (‖x‖ + 1) := by gcongr
    _ = ε := by field_simp

/-! ### Powers of `e^{σT}` near `q(T)` -/

/-- The conversion levels with a given pair `(q, σ)`: there are arbitrarily high ones at which the error
`2η_{n+1} + |q'|₁τ̃_n` of Theorem 3.2(c) is at most `ε`. -/
theorem NTower.RichTargets.exists_level {𝔗 : NTower} (hq : 𝔗.RichTargets) {q : ℂ[X]}
    (hqm : q ∈ QiTargets₀) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, N ≤ n ∧ ¬ 𝔗.sep n ∧ 𝔗.q n = q ∧ 𝔗.σ n = σ ∧
      2 * 𝔗.η (n + 1) + l1 (derivative q) * tauTail 𝔗.τ n ≤ ε := by
  have h0 : Tendsto (fun n => l1 (derivative q) * tauTail 𝔗.τ n) atTop (𝓝 0) := by
    simpa using (TowerAux.tendsto_tauTail 𝔗).const_mul (l1 (derivative q))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (h0.eventually_le_const (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := 𝔗.N6_tendsto (ε / 4) (by positivity)
  obtain ⟨n, hn, hs, hqn, hσn⟩ := hq q hqm.1 hqm.2 σ hσ (max N (max N₁ N₂))
  have h1 := hN₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have h2 := hN₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn) hs
  exact ⟨n, (le_max_left _ _).trans hn, hs, hqn, hσn, by linarith⟩

namespace NTower.IsLimit

variable {𝔗 : NTower} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} {T : L2 →L[ℂ] L2}

/-- Theorem 3.2(d), first paragraph of the proof: for every target `q` and each sign `σ`, `q(T)x` lies in the
closure of the orbit of `x` under `e^{σT}`, and `q(T)*x` in that under `(e^{σT})*`. -/
theorem aeval_mem_closure_orbit (hι : IsNEmbedding 𝔗 ι) (hc : 𝔗.ConvBound ι T)
    (hq : 𝔗.RichTargets) {q : ℂ[X]} (hqm : q ∈ QiTargets₀) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x : L2) :
    aeval T q x ∈ closure (Set.range fun n : ℕ => (⇑(exp ((σ : ℂ) • T)))^[n] x) ∧
    adjoint (aeval T q) x ∈
      closure (Set.range fun n : ℕ => (⇑(adjoint (exp ((σ : ℂ) • T))))^[n] x) := by
  have key : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ n, N ≤ n ∧ ∃ c : ℕ,
      ‖exp ((σ : ℂ) • T) ^ c‖ ≤ max 1 ‖aeval T q‖ + 1 ∧
      ‖(exp ((σ : ℂ) • T) ^ c - aeval T q) ∘L (ι n).toContinuousLinearMap‖ ≤ ε ∧
      ‖adjoint (exp ((σ : ℂ) • T) ^ c - aeval T q) ∘L (ι n).toContinuousLinearMap‖ ≤ ε := by
    intro N ε hε
    obtain ⟨n, hn, hs, rfl, rfl, hle⟩ := hq.exists_level hqm hσ N (lt_min hε one_pos)
    refine ⟨n, hn, 𝔗.c n, ?_, ?_, ?_⟩ <;> rw [exp_sign_smul_pow]
    · have := hc.norm_le n hs
      linarith [hle.trans (min_le_right _ _)]
    · exact (hc.fwd n hs).trans (hle.trans (min_le_left _ _))
    · exact (hc.adj n hs).trans (hle.trans (min_le_left _ _))
  have hdense := hι.dense_iUnion
  constructor
  · refine mem_closure_orbit_of_approx ι (TowerAux.exists_iota_eq hι) hdense _ _
      (M := max 1 ‖aeval T q‖ + 1) (fun N ε hε => ?_) x
    obtain ⟨n, hn, c, h1, h2, -⟩ := key N ε hε
    exact ⟨n, hn, c, h1, le_of_opNorm_le _ h2⟩
  · refine mem_closure_orbit_of_approx ι (TowerAux.exists_iota_eq hι) hdense _ _
      (M := max 1 ‖aeval T q‖ + 1) (fun N ε hε => ?_) x
    obtain ⟨n, hn, c, h1, -, h3⟩ := key N ε hε
    refine ⟨n, hn, c, ?_, fun v => ?_⟩
    · rwa [← adjoint_pow, LinearIsometryEquiv.norm_map]
    · rw [← adjoint_pow, ← map_sub]
      exact le_of_opNorm_le _ h3 v

/-- **Theorem 3.2(d)** for one sign `σ`: every nonzero vector is hypercyclic for `e^{σT}` and `(e^{σT})*`. -/
theorem isHypercyclic_sign (hT : 𝔗.IsLimit ι T) (hι : IsNEmbedding 𝔗 ι) (hc : 𝔗.ConvBound ι T)
    (hq : 𝔗.RichTargets) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {x : L2} (hx : x ≠ 0) :
    IsHypercyclic (exp ((σ : ℂ) • T)) x ∧ IsHypercyclic (adjoint (exp ((σ : ℂ) • T))) x := by
  obtain ⟨hcyc, hcyc'⟩ := hT.isCyclic hι hx
  refine ⟨isHypercyclic_of_aeval_mem hcyc (aeval_mem_of_QiTargets₀ hT.norm_le isClosed_closure
      fun q hqm => (aeval_mem_closure_orbit hι hc hq hqm hσ x).1),
    isHypercyclic_of_aeval_mem hcyc' (aeval_mem_of_QiTargets₀
      ((LinearIsometryEquiv.norm_map _ _).trans_le hT.norm_le) isClosed_closure fun q hqm => ?_)⟩
  -- `q(T*) = q̄(T)*`, and `q̄` is a target
  have := (aeval_mem_closure_orbit hι hc hq (conjPoly_mem_QiTargets₀ hqm) hσ x).2
  rwa [← aeval_adjoint_conjPoly T (conjPoly q), conjPoly_conjPoly] at this

/-- **Theorem 3.2(d)**: if every pair `(q, σ)` with `q ∈ ℚ(i)[z]`, `q(0) ≠ 0`, and `σ ∈ {1,−1}` occurs at
infinitely many conversion levels, then every nonzero vector of `ℓ²` is hypercyclic for `e^T`, `e^{−T}`, `(e^T)*` and
`(e^{−T})*`. -/
theorem isHypercyclic (hT : 𝔗.IsLimit ι T) (hι : IsNEmbedding 𝔗 ι) (hc : 𝔗.ConvBound ι T)
    (hq : 𝔗.RichTargets) {x : L2} (hx : x ≠ 0) :
    IsHypercyclic (exp T) x ∧ IsHypercyclic (exp (-T)) x ∧
      IsHypercyclic (adjoint (exp T)) x ∧ IsHypercyclic (adjoint (exp (-T))) x := by
  have h1 := hT.isHypercyclic_sign hι hc hq (Or.inl rfl) hx
  have h2 := hT.isHypercyclic_sign hι hc hq (Or.inr rfl) hx
  rw [Int.cast_one, one_smul] at h1
  rw [show (((-1 : ℤ) : ℂ) • T) = -T by ext; simp] at h2
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

end NTower.IsLimit

end TwoSided
