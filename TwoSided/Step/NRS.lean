/-
TwoSided/Step/NRS.lean — Near, Reach, Split for the step with a tail.

Paper labels: `one:prop:nrs` (Proposition 4.5), `one:def:step` (Definition 4.3), `one:lem:structure` (Lemma 4.4),
`subsec:blocks` (Section 2.1), `eq:tests` (2.1), `eq:Lt` (2.2), `eq:lip` (3.1).

  Proposition 4.5 (Near, Reach, Split). "For the step of Definition 4.3, with any m ≥ 0, there is a number μ > 0
  with the following properties.
  (a) Near. ‖S − t⊗I_{D'}‖ ≤ τ and ‖S‖ ≤ 1.
  (b) Reach. If v,w ∈ K^{D'} satisfy ‖v‖,‖w‖ ≤ 2 and ‖√2 ι₋*v‖ ≥ ½, ‖√2 ι₊*w‖ ≥ ½, then there is
      p ∈ 𝒯(K^{D'},S) with Re⟨p(S)v, w⟩ ≥ μ.
  (c) Split. For all p₋,p₊ ∈ 𝒯(K,t) there is g ∈ 𝒯(K^{D'},S) with
      ‖g(S) − ι₋p₋(t)ι₋* − ι₊p₊(t)ι₊*‖ ≤ 7 L(t) τ."

Lean (in the namespace `TwoSided.StepParams`; `p : StepParams t e d` is the step, `ε` its last parameter).
* `near`, `reach`, `split`, and `nrs`, the proposition as it stands.
* `reach_pair`: for one pair (v,w) a test p with Re⟨p(S)v,w⟩ > 0. The number μ comes from the compactness of the
  set of the pairs: each pair has a neighbourhood on which one fixed test gives at least half of its value.
* `splitPoly ε s` is the paper's g_s, for s = ±1; `norm_aeval_splitPoly_sub_le` is the estimate with 7τ/2.
* The paper's inner product is linear in the first variable, Mathlib's in the second: ⟨p(S)v, w⟩ is
  `⟪w, aeval S p v⟫_ℂ`.
-/
import TwoSided.Basic.Chain
import TwoSided.Step.Structure
import TwoSided.Conv.Level

open Polynomial ContinuousLinearMap Topology
open scoped InnerProductSpace

noncomputable section

namespace TwoSided

open InvSubset

namespace StepParams

open Step

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ}
  (p : StepParams t e d) [FiniteDimensional ℂ K] {ε : ℝ}

omit [FiniteDimensional ℂ K] in
theorem norm_mul_le_one' {A B : p.Space →L[ℂ] p.Space} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (norm_mul_le A B).trans ((mul_le_mul hA hB (norm_nonneg B) zero_le_one).trans_eq (one_mul 1))

/-! ### (a) Near -/

/-- **Proposition 4.5(a), Near.** -/
theorem near (hε : 0 < ε) (hΓ : ε * ‖p.Γ‖ ≤ p.τ) : ‖p.S ε - ampl p.D' t‖ ≤ p.τ ∧ ‖p.S ε‖ ≤ 1 :=
  ⟨p.norm_S_sub_x_le hε hΓ, p.norm_S_le_one hε hΓ⟩

/-! ### (b) Reach -/

/-- `ι₋*S^{d²} = ε^d ι₋*y^d = 0` -/
theorem slot_zero_S_pow (hε : 0 < ε) (v : p.Space) : slot 0 ((p.S ε ^ (d * d)) v) = 0 := by
  rw [pow_mul, p.S_pow_d hε, _root_.smul_pow, smul_apply, map_smul, slot_zero_y_pow, p.block.2.2.1]
  simp

/-- `S^{d(d+m)}ι₊ = ε^{d+m}y^{d+m}ι₊ = 0` -/
theorem S_pow_ιp (hε : 0 < ε) (b : K) : (p.S ε ^ (d * (d + p.m))) (p.ιp b) = 0 := by
  have h : (p.y ^ (d + p.m)) (p.ιp b) = 0 := DFunLike.congr_fun p.y_pow_ιp b
  rw [pow_mul, p.S_pow_d hε, _root_.smul_pow, smul_apply, h, smul_zero]

/-- Proof of Proposition 4.5(b), for one pair: if `v` has a component in the first copy of `K` and `w` one in the
second, there is a test with `Re⟨p(S)v, w⟩ > 0`. -/
theorem reach_pair (hε : 0 < ε) {v w : p.Space} (hv : slot 0 v ≠ 0) (hw : slot (p.D - 1) w ≠ 0) :
    ∃ g ∈ NTests (p.S ε) (d * p.D'), 0 < (⟪w, aeval (p.S ε) g v⟫_ℂ).re := by
  have hb := p.isBlock_S hε
  have hD := p.four_le_D
  have hD1 : p.D - 1 < p.D' := by have := p.D_le_D'; omega
  have hd := p.d_pos
  have hv0 : v ≠ 0 := fun h => hv (by rw [h, map_zero])
  -- the order `k` of `v` is less than `d²`
  obtain ⟨k, ⟨_, hk1, hk2⟩, _⟩ := hb.existsUnique_order hv0
  have hk : k < d * d := by
    by_contra h
    obtain ⟨u, hu⟩ := range_pow_antitone (p.S ε) (not_lt.1 h) hk1
    exact hv (by rw [← hu]; exact p.slot_zero_S_pow hε u)
  -- `w₊ = ι₊ι₊*w` lies in `ker S^{d(d+m)} = ran S^{d(D-d)}`, which is contained in `ran S^{k+2}`
  set b := slot (p.D - 1) w with hbdef
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le p.D_ge
  have hexp : d * p.D' = d * (d + p.m) + (d * d + 2 * d + d * r) := by rw [p.D'_eq, hr]; ring
  have hw1 : p.ιp b ∈ LinearMap.range (p.S ε ^ (k + 2)).toLinearMap := by
    have h1 : p.ιp b ∈ LinearMap.ker (p.S ε ^ (d * (d + p.m))).toLinearMap := p.S_pow_ιp hε b
    rw [hb.ker_pow_eq_range (by omega)] at h1
    exact range_pow_antitone (p.S ε) (by omega) h1
  obtain ⟨q, hq⟩ : ∃ q : ℂ[X], (p.S ε ^ 2) (aeval (p.S ε) q v) = p.ιp b := by
    have h1 := hb.setOf_pow_aeval_eq_range hk1 hk2 2
    exact h1.ge hw1
  -- reduction of `z²q` modulo `z^{dD'}`
  set N := d * p.D' with hN
  have hN2 : 2 ≤ N := by omega
  have hm : (X ^ N : ℂ[X]).Monic := monic_X_pow N
  set g := (X ^ 2 * q) %ₘ X ^ N with hg
  have hmod := modByMonic_add_div (X ^ 2 * q) (X ^ N : ℂ[X])
  have hgdeg : g.natDegree < N := by
    have := natDegree_modByMonic_lt (X ^ 2 * q) hm fun h1 => by
      have := congrArg natDegree h1
      rw [natDegree_X_pow, natDegree_one] at this
      omega
    rwa [natDegree_X_pow] at this
  have hgX : X ^ 2 ∣ g := by
    have h1 : X ^ 2 ∣ X ^ N * ((X ^ 2 * q) /ₘ X ^ N) := (pow_dvd_pow X hN2).mul_right _
    exact (dvd_add_left h1).1 (by rw [hmod]; exact dvd_mul_right _ _)
  have hgv : aeval (p.S ε) g v = p.ιp b := by
    have h1 := congrArg (aeval (p.S ε)) hmod
    rw [map_add, hb.aeval_eq_zero_of_dvd (dvd_mul_right _ _), add_zero, map_mul, map_pow, aeval_X] at h1
    rw [hg, h1, clm_mul_apply, hq]
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hw
  have hinner : (⟪w, aeval (p.S ε) g v⟫_ℂ).re = ‖b‖ ^ 2 := by
    rw [hgv, ← inner_conj_symm, Complex.conj_re, ιp_apply, inner_bracket, ← hbdef]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) b
  have hc : 0 < ‖aeval (p.S ε) g‖ := by
    refine norm_pos_iff.2 fun h => hw ?_
    rw [h, zero_apply] at hgv
    rw [← slot_bracket_self hD1 b, ← ιp_apply, ← hgv, map_zero]
  refine ⟨((‖aeval (p.S ε) g‖⁻¹ : ℝ) : ℂ) • g, ⟨dvd_smul_of_dvd _ hgX,
    (natDegree_smul_le _ _).trans_lt hgdeg, ?_⟩, ?_⟩
  · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hc).le,
      inv_mul_cancel₀ hc.ne']
  · rw [map_smul, smul_apply, inner_smul_right, Complex.re_ofReal_mul, hinner]
    positivity

/-- **Proposition 4.5(b), Reach.** The number `μ` depends on all parameters of the step, `ε` included. -/
theorem reach (hε : 0 < ε) : ∃ μ : ℝ, 0 < μ ∧ ∀ v w : p.Space, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
    1 / 2 ≤ ‖((√2 : ℝ) : ℂ) • adjoint p.ιm.toContinuousLinearMap v‖ →
    1 / 2 ≤ ‖((√2 : ℝ) : ℂ) • adjoint p.ιp.toContinuousLinearMap w‖ →
    ∃ g ∈ NTests (p.S ε) (d * p.D'), μ ≤ (⟪w, aeval (p.S ε) g v⟫_ℂ).re := by
  set A : Set (p.Space × p.Space) := {z | (‖z.1‖ ≤ 2 ∧ ‖z.2‖ ≤ 2) ∧
    1 / 2 ≤ ‖((√2 : ℝ) : ℂ) • slot 0 z.1‖ ∧ 1 / 2 ≤ ‖((√2 : ℝ) : ℂ) • slot (p.D - 1) z.2‖} with hA
  have hcomp : IsCompact A := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have c1 : Continuous fun z : p.Space × p.Space => ‖z.1‖ := by fun_prop
      have c2 : Continuous fun z : p.Space × p.Space => ‖z.2‖ := by fun_prop
      have c3 : Continuous fun z : p.Space × p.Space => ‖((√2 : ℝ) : ℂ) • slot 0 z.1‖ := by fun_prop
      have c4 : Continuous fun z : p.Space × p.Space => ‖((√2 : ℝ) : ℂ) • slot (p.D - 1) z.2‖ := by
        fun_prop
      exact ((isClosed_le c1 continuous_const).inter (isClosed_le c2 continuous_const)).inter
        ((isClosed_le continuous_const c3).inter (isClosed_le continuous_const c4))
    · refine (Metric.isBounded_closedBall (x := (0 : p.Space × p.Space)) (r := 2)).subset ?_
      rintro z ⟨⟨h1, h2⟩, _⟩
      rw [mem_closedBall_zero_iff]
      exact max_le h1 h2
  have key : ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ A, ∃ g ∈ NTests (p.S ε) (d * p.D'),
      μ ≤ (⟪z.2, aeval (p.S ε) g z.1⟫_ℂ).re := by
    refine hcomp.induction_on (p := fun s => ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ s,
      ∃ g ∈ NTests (p.S ε) (d * p.D'), μ ≤ (⟪z.2, aeval (p.S ε) g z.1⟫_ℂ).re) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, fun z hz => absurd hz (Set.notMem_empty z)⟩
    · rintro s s' hs ⟨μ, h0, h⟩
      exact ⟨μ, h0, fun z hz => h z (hs hz)⟩
    · rintro s s' ⟨μ, h0, h⟩ ⟨μ', h0', h'⟩
      refine ⟨min μ μ', lt_min h0 h0', fun z hz => ?_⟩
      rcases hz with hz | hz
      · obtain ⟨g, hg, h1⟩ := h z hz; exact ⟨g, hg, (min_le_left _ _).trans h1⟩
      · obtain ⟨g, hg, h1⟩ := h' z hz; exact ⟨g, hg, (min_le_right _ _).trans h1⟩
    · -- near `z` the test of `z` gives at least half of its value at `z`
      rintro z ⟨_, h1, h2⟩
      have hne {b : K} (h : 1 / 2 ≤ ‖((√2 : ℝ) : ℂ) • b‖) : b ≠ 0 := by
        rintro rfl
        rw [smul_zero, norm_zero] at h
        norm_num at h
      obtain ⟨g, hg, h3⟩ := p.reach_pair hε (hne h1) (hne h2)
      have hcont : Continuous fun z : p.Space × p.Space => (⟪z.2, aeval (p.S ε) g z.1⟫_ℂ).re := by
        fun_prop
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hcont.continuousAt.eventually (lt_mem_nhds (half_lt_self h3))),
        _, half_pos h3, fun z' hz' => ⟨g, hg, le_of_lt hz'⟩⟩
  obtain ⟨μ, h0, h⟩ := key
  refine ⟨μ, h0, fun v w hv hw h1 h2 => ?_⟩
  rw [adjoint_ιm] at h1
  rw [adjoint_ιp] at h2
  exact h (v, w) ⟨⟨hv, hw⟩, h1, h2⟩

/-! ### (c) Split -/

/-- The polynomial `g_s(z) = ½ (ε^{-2} z^{2d} + s ε^{-1} z^{d+1})`; the paper's `g_±` for `s = ±1`. -/
def splitPoly (_p : StepParams t e d) (ε : ℝ) (s : ℂ) : ℂ[X] :=
  C (1 / 2 : ℂ) * (C (((ε : ℂ)⁻¹) ^ 2) * X ^ (2 * d) + C (s * (ε : ℂ)⁻¹) * X ^ (d + 1))

omit [FiniteDimensional ℂ K] in
theorem X_sq_dvd_splitPoly (s : ℂ) : X ^ 2 ∣ p.splitPoly ε s := by
  have hd := p.d_pos
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)) _

omit [FiniteDimensional ℂ K] in
theorem natDegree_splitPoly_le (s : ℂ) : (p.splitPoly ε s).natDegree ≤ 2 * d := by
  have hd := p.d_pos
  refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  · exact natDegree_C_mul_X_pow_le _ _
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- `g_s(S) = ½ (y² + s Sy)` -/
theorem aeval_splitPoly (hε : 0 < ε) (s : ℂ) :
    aeval (p.S ε) (p.splitPoly ε s) = (1 / 2 : ℂ) • (p.y * p.y + s • (p.S ε * p.y)) := by
  have h0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have hy2 : p.S ε ^ (2 * d) = ((ε : ℂ) ^ 2) • (p.y * p.y) := by
    rw [mul_comm, pow_mul, p.S_pow_d hε, _root_.smul_pow, pow_two p.y]
  have hy1 : p.S ε ^ (d + 1) = (ε : ℂ) • (p.S ε * p.y) := by
    rw [pow_succ', p.S_pow_d hε, mul_smul_comm]
  have hC (a : ℂ) (q : ℂ[X]) : aeval (p.S ε) (C a * q) = a • aeval (p.S ε) q := by
    rw [← smul_eq_C_mul, map_smul]
  have h1 : (ε : ℂ)⁻¹ ^ 2 * (ε : ℂ) ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
  have h2 : s * (ε : ℂ)⁻¹ * ε = s := by rw [mul_assoc, inv_mul_cancel₀ h0, mul_one]
  rw [splitPoly, hC, map_add, hC, hC, map_pow, map_pow, aeval_X, hy2, hy1, smul_smul, smul_smul, h1, h2,
    one_smul]

/-- `‖g_s(S)‖ ≤ 1` for `|s| ≤ 1` -/
theorem norm_aeval_splitPoly_le (hε : 0 < ε) (hΓ : ε * ‖p.Γ‖ ≤ p.τ) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ‖aeval (p.S ε) (p.splitPoly ε s)‖ ≤ 1 := by
  have hy := p.norm_y_le_one
  have h1 : ‖p.y * p.y‖ ≤ 1 := p.norm_mul_le_one' hy hy
  have h2 : ‖s • (p.S ε * p.y)‖ ≤ 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (p.norm_mul_le_one' (p.norm_S_le_one hε hΓ) hy)
  rw [p.aeval_splitPoly hε, norm_smul]
  have h3 := norm_add_le (p.y * p.y) (s • (p.S ε * p.y))
  norm_num
  linarith

/-- With `A = x(P₊ - P₋)`: `A² = x²(P₊ + P₋)` and `xA = x²(P₊ - P₋)`. -/
theorem A_mul_A : (p.x * (p.Pp - p.Pm)) * (p.x * (p.Pp - p.Pm)) = p.x ^ 2 * (p.Pp + p.Pm) := by
  have hD := p.four_le_D
  have hD1 : p.D - 1 < p.D' := by have := p.D_le_D'; omega
  ext1 v
  simp only [clm_mul_apply, sub_apply, add_apply, Pm_apply, Pp_apply, map_sub, map_add, x_bracket, pow_two,
    slot_bracket_self p.D'_pos, slot_bracket_self hD1, slot_bracket_ne (n := p.D') (show 0 ≠ p.D - 1 by omega),
    slot_bracket_ne (n := p.D') (show p.D - 1 ≠ 0 by omega), map_zero]
  abel

/-- The estimate `‖g_±(S) - x²P_±‖ ≤ 7τ/2`; the operator `Q` is `x²P_±`, given by `Q = ½(A² ± xA)`. -/
theorem norm_aeval_splitPoly_sub_le (hε : 0 < ε) (hΓ : ε * ‖p.Γ‖ ≤ p.τ) {s : ℂ} (hs : ‖s‖ ≤ 1)
    {Q : p.Space →L[ℂ] p.Space}
    (hQ : Q = (1 / 2 : ℂ) • ((p.x * (p.Pp - p.Pm)) * (p.x * (p.Pp - p.Pm)) +
      s • (p.x * (p.x * (p.Pp - p.Pm))))) :
    ‖aeval (p.S ε) (p.splitPoly ε s) - Q‖ ≤ 7 / 2 * p.τ := by
  set A := p.x * (p.Pp - p.Pm) with hA
  have hτ := p.τ_pos
  have hyA : ‖p.y - A‖ ≤ 2 * p.τ := p.norm_y_sub_le
  have hSx := p.norm_S_sub_x_le hε hΓ
  have hy := p.norm_y_le_one
  have hS := p.norm_S_le_one hε hΓ
  have hA1 : ‖A‖ ≤ 1 := by
    -- `A` acts as `-t` in slot `0`, as `t` in slot `D-1`, and as `0` in the others
    have hD := p.four_le_D
    refine p.norm_mul_le_one' p.norm_x_le_one ?_
    refine opNorm_le_of_slot zero_le_one {0, p.D - 1} id (Set.injOn_id _) ?_ ?_
    · intro v j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [sub_apply, Pp_apply, Pm_apply, map_sub, slot_bracket_ne hj.1, slot_bracket_ne hj.2, sub_zero]
    · intro v j hj
      have hD1 : p.D - 1 < p.D' := by have := p.D_le_D'; omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · rw [sub_apply, Pp_apply, Pm_apply, map_sub, slot_bracket_ne (by omega),
          slot_bracket_self p.D'_pos, zero_sub, norm_neg, one_mul, id]
      · rw [sub_apply, Pp_apply, Pm_apply, map_sub, slot_bracket_self hD1,
          slot_bracket_ne (by omega), sub_zero, one_mul, id]
  have h1 : ‖p.y * p.y - A * A‖ ≤ 4 * p.τ := by
    have h : p.y * p.y - A * A = p.y * (p.y - A) + (p.y - A) * A := by
      rw [sub_mul, mul_sub]; abel
    have h2 : ‖p.y * (p.y - A)‖ ≤ 1 * (2 * p.τ) := (norm_mul_le _ _).trans (by gcongr)
    have h3 : ‖(p.y - A) * A‖ ≤ 2 * p.τ * 1 := (norm_mul_le _ _).trans (by gcongr)
    rw [h]; linarith [norm_add_le (p.y * (p.y - A)) ((p.y - A) * A)]
  have h2 : ‖s • (p.S ε * p.y - p.x * A)‖ ≤ 3 * p.τ := by
    have h : p.S ε * p.y - p.x * A = (p.S ε - p.x) * p.y + p.x * (p.y - A) := by
      rw [sub_mul, mul_sub]; abel
    have h2 : ‖(p.S ε - p.x) * p.y‖ ≤ p.τ * 1 := (norm_mul_le _ _).trans (by gcongr)
    have h3 : ‖p.x * (p.y - A)‖ ≤ 1 * (2 * p.τ) :=
      (norm_mul_le _ _).trans (by gcongr; exact p.norm_x_le_one)
    have h4 := norm_add_le ((p.S ε - p.x) * p.y) (p.x * (p.y - A))
    rw [norm_smul, h]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (by linarith)
  rw [p.aeval_splitPoly hε, hQ,
    show (1 / 2 : ℂ) • (p.y * p.y + s • (p.S ε * p.y)) - (1 / 2 : ℂ) • (A * A + s • (p.x * A)) =
      (1 / 2 : ℂ) • ((p.y * p.y - A * A) + s • (p.S ε * p.y - p.x * A)) by module, norm_smul]
  have h3 := norm_add_le (p.y * p.y - A * A) (s • (p.S ε * p.y - p.x * A))
  norm_num
  linarith

/-- `Σ_i |q_i| (i+2) ≤ |p'|₁` for `p = z²q` -/
theorem _root_.TwoSided.Step.sum_coeff_mul_le_l1_derivative (q : ℂ[X]) :
    ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖ * ((i : ℝ) + 2) ≤ l1 (derivative (X ^ 2 * q)) := by
  have h0 : ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖ * ((i : ℝ) + 2) =
      ∑ i ∈ q.support, ‖q.coeff i‖ * ((i : ℝ) + 2) := by
    refine (Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_).symm
    · exact Finset.mem_range_succ_iff.2 (le_natDegree_of_mem_supp k hk)
    · rw [notMem_support_iff.1 hk, norm_zero, zero_mul]
  have h1 : ∑ i ∈ q.support, ‖q.coeff i‖ * ((i : ℝ) + 2) =
      ∑ k ∈ q.support.image (fun i : ℕ => i + 2), ((k : ℕ) : ℝ) * ‖(X ^ 2 * q).coeff k‖ := by
    rw [Finset.sum_image fun a _ b _ h => Nat.add_right_cancel h]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_X_pow_mul]; push_cast; ring
  rw [h0, h1, l1_derivative]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro k hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
  rw [mem_support_iff, coeff_X_pow_mul]
  exact mem_support_iff.1 hi

/-- The sum over `i` in the proof of Proposition 4.5(c): if `‖G - Q‖ ≤ 7τ/2` and `‖G‖ ≤ 1`, then
`‖q(S)G - q(x)Q‖ ≤ (7τ/4) |p'|₁` for `p = z²q`. -/
theorem norm_aeval_mul_sub_le (hε : 0 < ε) (hΓ : ε * ‖p.Γ‖ ≤ p.τ) {G Q : p.Space →L[ℂ] p.Space}
    (hG : ‖G‖ ≤ 1) (hGQ : ‖G - Q‖ ≤ 7 / 2 * p.τ) (q : ℂ[X]) :
    ‖aeval (p.S ε) q * G - aeval p.x q * Q‖ ≤ 7 / 4 * p.τ * l1 (derivative (X ^ 2 * q)) := by
  have hτ := p.τ_pos
  have hx := p.norm_x_le_one
  have hterm (i : ℕ) : ‖p.S ε ^ i * G - p.x ^ i * Q‖ ≤ 7 / 4 * p.τ * ((i : ℝ) + 2) := by
    have h : p.S ε ^ i * G - p.x ^ i * Q = (p.S ε ^ i - p.x ^ i) * G + p.x ^ i * (G - Q) := by
      rw [sub_mul, mul_sub]; abel
    have h1 : ‖p.S ε ^ i - p.x ^ i‖ ≤ i * p.τ := by
      have := norm_pow_sub_pow_le' (p.norm_S_le_one hε hΓ) hx i
      rw [one_pow, mul_one] at this
      exact this.trans (by gcongr; exact p.norm_S_sub_x_le hε hΓ)
    have h2 : ‖p.x ^ i‖ ≤ 1 := by
      cases i with
      | zero => rw [pow_zero]; exact norm_id_le
      | succ i => exact (norm_pow_le' _ i.succ_pos).trans (pow_le_one₀ (norm_nonneg _) hx)
    have h3 : ‖(p.S ε ^ i - p.x ^ i) * G‖ ≤ i * p.τ * 1 := (norm_mul_le _ _).trans (by gcongr)
    have h4 : ‖p.x ^ i * (G - Q)‖ ≤ 1 * (7 / 2 * p.τ) := (norm_mul_le _ _).trans (by gcongr)
    have h5 : 0 ≤ (i : ℝ) * p.τ := by positivity
    rw [h]
    linarith [norm_add_le ((p.S ε ^ i - p.x ^ i) * G) (p.x ^ i * (G - Q))]
  have hsum : aeval (p.S ε) q * G - aeval p.x q * Q =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • (p.S ε ^ i * G - p.x ^ i * Q) := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, smul_mul_assoc, smul_sub]
  rw [hsum]
  calc _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), 7 / 4 * p.τ * (‖q.coeff i‖ * ((i : ℝ) + 2)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left (hterm i) (norm_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_coeff_mul_le_l1_derivative q) (by positivity)

omit [FiniteDimensional ℂ K] in
/-- `q(x)[b]_j = [q(t)b]_j` -/
theorem aeval_x_bracket (q : ℂ[X]) (j : ℕ) (b : K) :
    aeval p.x q (bracket j b) = bracket j (aeval t q b) :=
  (DFunLike.congr_fun (comp_aeval_eq (A := t) (B := p.x) (D := bracket j)
    (ContinuousLinearMap.ext fun b => (p.x_bracket j b).symm) q) b).symm

/-- The operator `C = ι₋p₋(t)ι₋* + ι₊p₊(t)ι₊*`, in terms of the slots -/
theorem splitTarget_apply (pm pp : ℂ[X]) (v : p.Space) :
    (p.ιm.toContinuousLinearMap ∘L aeval t pm ∘L adjoint p.ιm.toContinuousLinearMap +
      p.ιp.toContinuousLinearMap ∘L aeval t pp ∘L adjoint p.ιp.toContinuousLinearMap) v =
    bracket 0 (aeval t pm (slot 0 v)) + bracket (p.D - 1) (aeval t pp (slot (p.D - 1) v)) := by
  rw [adjoint_ιm, adjoint_ιp]; rfl

/-- **Proposition 4.5(c), Split.** -/
theorem split (hε : 0 < ε) (hΓ : ε * ‖p.Γ‖ ≤ p.τ) {pm pp : ℂ[X]} (hpm : pm ∈ NTests t d)
    (hpp : pp ∈ NTests t d) : ∃ g ∈ NTests (p.S ε) (d * p.D'),
      ‖aeval (p.S ε) g -
        (p.ιm.toContinuousLinearMap ∘L aeval t pm ∘L adjoint p.ιm.toContinuousLinearMap +
          p.ιp.toContinuousLinearMap ∘L aeval t pp ∘L adjoint p.ιp.toContinuousLinearMap)‖ ≤
        7 * Lconst t d * p.τ := by
  have hD := p.four_le_D
  have hd := p.d_pos
  have hτ := p.τ_pos
  have hD1 : p.D - 1 < p.D' := by have := p.D_le_D'; omega
  set T := p.ιm.toContinuousLinearMap ∘L aeval t pm ∘L adjoint p.ιm.toContinuousLinearMap +
    p.ιp.toContinuousLinearMap ∘L aeval t pp ∘L adjoint p.ιp.toContinuousLinearMap with hT
  have hTv (v : p.Space) : T v =
      bracket 0 (aeval t pm (slot 0 v)) + bracket (p.D - 1) (aeval t pp (slot (p.D - 1) v)) :=
    p.splitTarget_apply pm pp v
  -- `‖C‖ ≤ 1`
  have hT1 : ‖T‖ ≤ 1 := by
    refine opNorm_le_of_slot zero_le_one {0, p.D - 1} id (Set.injOn_id _) ?_ ?_
    · intro v j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hTv, map_add, slot_bracket_ne hj.1, slot_bracket_ne hj.2, add_zero]
    · intro v j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · rw [hTv, map_add, slot_bracket_self p.D'_pos, slot_bracket_ne (by omega), add_zero]
        exact le_of_opNorm_le _ hpm.2.2 _
      · rw [hTv, map_add, slot_bracket_self hD1, slot_bracket_ne (by omega), zero_add]
        exact le_of_opNorm_le _ hpp.2.2 _
  obtain ⟨qm, hqm⟩ := hpm.1
  obtain ⟨qp, hqp⟩ := hpp.1
  -- `x²P_± = ½(A² ± xA)`
  have hAA := p.A_mul_A
  have hQp : p.x ^ 2 * p.Pp = (1 / 2 : ℂ) • ((p.x * (p.Pp - p.Pm)) * (p.x * (p.Pp - p.Pm)) +
      (1 : ℂ) • (p.x * (p.x * (p.Pp - p.Pm)))) := by
    rw [hAA, ← mul_assoc, ← pow_two, mul_add, mul_sub]; module
  have hQm : p.x ^ 2 * p.Pm = (1 / 2 : ℂ) • ((p.x * (p.Pp - p.Pm)) * (p.x * (p.Pp - p.Pm)) +
      (-1 : ℂ) • (p.x * (p.x * (p.Pp - p.Pm)))) := by
    rw [hAA, ← mul_assoc, ← pow_two, mul_add, mul_sub]; module
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := norm_one.le
  have h1' : ‖(-1 : ℂ)‖ ≤ 1 := by rw [norm_neg, norm_one]
  have hm := p.norm_aeval_mul_sub_le hε hΓ (p.norm_aeval_splitPoly_le hε hΓ h1')
    (p.norm_aeval_splitPoly_sub_le hε hΓ h1' hQm) qm
  have hp := p.norm_aeval_mul_sub_le hε hΓ (p.norm_aeval_splitPoly_le hε hΓ h1)
    (p.norm_aeval_splitPoly_sub_le hε hΓ h1 hQp) qp
  rw [← hqm] at hm
  rw [← hqp] at hp
  have hLm := l1_derivative_le_Lconst p.block hpm
  have hLp := l1_derivative_le_Lconst p.block hpp
  -- the polynomial `g₀`
  set g₀ := qm * p.splitPoly ε (-1) + qp * p.splitPoly ε 1 with hg₀
  have hTx : T = aeval p.x qm * (p.x ^ 2 * p.Pm) + aeval p.x qp * (p.x ^ 2 * p.Pp) := by
    ext1 v
    rw [hTv, hqm, hqp, add_apply, clm_mul_apply, clm_mul_apply, clm_mul_apply, clm_mul_apply, Pm_apply,
      Pp_apply, x_pow_bracket, x_pow_bracket, aeval_x_bracket, aeval_x_bracket, mul_comm (X ^ 2) qm,
      mul_comm (X ^ 2) qp]
    simp only [map_mul, map_pow, aeval_X, clm_mul_apply]
  have hr : ‖aeval (p.S ε) g₀ - T‖ ≤ 7 / 2 * Lconst t d * p.τ := by
    rw [hTx, hg₀, map_add, map_mul, map_mul, add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add hm hp).trans ?_)
    have := mul_le_mul_of_nonneg_left hLm (show 0 ≤ 7 / 4 * p.τ by positivity)
    have := mul_le_mul_of_nonneg_left hLp (show 0 ≤ 7 / 4 * p.τ by positivity)
    linarith
  have hX : X ^ 2 ∣ g₀ := dvd_add (dvd_mul_of_dvd_right (p.X_sq_dvd_splitPoly _) _)
    (dvd_mul_of_dvd_right (p.X_sq_dvd_splitPoly _) _)
  have hdegq {q r : ℂ[X]} (h : r = X ^ 2 * q) (hr : r.natDegree < d) : q.natDegree ≤ d - 1 := by
    by_cases hq : q = 0
    · rw [hq, natDegree_zero]; exact Nat.zero_le _
    · rw [h, natDegree_X_pow_mul 2 hq] at hr; omega
  have hdeg : g₀.natDegree < d * p.D' := by
    have h3 : 4 * d ≤ d * p.D' := by
      rw [mul_comm]; exact Nat.mul_le_mul_left d (hD.trans p.D_le_D')
    refine lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (show d - 1 + 2 * d < _ by omega)
    · exact natDegree_mul_le.trans (add_le_add (hdegq hqm hpm.2.1) (p.natDegree_splitPoly_le _))
    · exact natDegree_mul_le.trans (add_le_add (hdegq hqp hpp.2.1) (p.natDegree_splitPoly_le _))
  -- the normalization
  obtain ⟨g, hg, h2⟩ := exists_mem_NTests_of_near hX hdeg hT1 hr
  refine ⟨g, hg, ?_⟩
  linarith [norm_sub_le_norm_sub_add_norm_sub (aeval (p.S ε) g) (aeval (p.S ε) g₀) T]

/-! ### The proposition -/

/-- **Proposition 4.5** (Near, Reach, Split), for every step with a tail and every `m ≥ 0`. -/
theorem nrs (hε : 0 < ε) (hΓ : ε * ‖p.Γ‖ ≤ p.τ) : ∃ μ : ℝ, 0 < μ ∧
    -- (a) Near
    (‖p.S ε - ampl p.D' t‖ ≤ p.τ ∧ ‖p.S ε‖ ≤ 1) ∧
    -- (b) Reach
    (∀ v w : p.Space, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
      1 / 2 ≤ ‖((√2 : ℝ) : ℂ) • adjoint p.ιm.toContinuousLinearMap v‖ →
      1 / 2 ≤ ‖((√2 : ℝ) : ℂ) • adjoint p.ιp.toContinuousLinearMap w‖ →
      ∃ g ∈ NTests (p.S ε) (d * p.D'), μ ≤ (⟪w, aeval (p.S ε) g v⟫_ℂ).re) ∧
    -- (c) Split
    ∀ pm pp : ℂ[X], pm ∈ NTests t d → pp ∈ NTests t d → ∃ g ∈ NTests (p.S ε) (d * p.D'),
      ‖aeval (p.S ε) g -
        (p.ιm.toContinuousLinearMap ∘L aeval t pm ∘L adjoint p.ιm.toContinuousLinearMap +
          p.ιp.toContinuousLinearMap ∘L aeval t pp ∘L adjoint p.ιp.toContinuousLinearMap)‖ ≤
        7 * Lconst t d * p.τ := by
  obtain ⟨μ, h0, h⟩ := p.reach hε
  exact ⟨μ, h0, p.near hε hΓ, h, fun _ _ => p.split hε hΓ⟩

end StepParams

end TwoSided
