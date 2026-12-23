import Mathlib

/-!
# The roots of the exponential conversion step

Paper labels: `lem:roots` (Lemma 5.2), `subsec:expconv` (Section 5.1).

Paper (`two_sided.tex`), Section 5.1:

> **Lemma 5.2.** Let `q` be a polynomial with `q(0) ≠ 0`, and let `m ≥ 1` be an integer. There are
> numbers `b > 0` and `c₁ ≥ 1` such that for every real number `c ≥ c₁` and each `σ ∈ {1,-1}` the
> equation `e^{σcζ} = q(ζ)` has at least `m` distinct solutions in the disc `{ζ : |ζ| ≤ b/c}`.

Lean names.
* `exists_log_branch`: a branch `L` of `log q` on a closed disc at `0`, bounded and Lipschitz there.
  The paper takes any analytic branch on a disc without zeros of `q`; here
  `L ζ = log (q ζ / q 0) + log (q 0)` on a disc on which `|q ζ / q 0 - 1| ≤ 1/2`.
* `exists_exp_roots`: Lemma 5.2. "At least `m` distinct solutions" is a `Finset` of `m` solutions.
  The proof is the paper's: for each `j < m` the map `ζ ↦ σ (L ζ + 2πij)/c` is a contraction of the
  disc, and its fixed point determines `j`.
-/

open Polynomial Metric

noncomputable section

namespace TwoSided

/-- A branch of `log q` on a closed disc at `0`, with a bound and a Lipschitz constant. -/
theorem exists_log_branch (q : ℂ[X]) (hq : q.coeff 0 ≠ 0) :
    ∃ (L : ℂ → ℂ) (r M₀ M₁ : ℝ), 0 < r ∧ 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ ζ ∈ closedBall (0 : ℂ) r, Complex.exp (L ζ) = q.eval ζ) ∧
      (∀ ζ ∈ closedBall (0 : ℂ) r, ‖L ζ‖ ≤ M₀) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) r, ∀ ζ' ∈ closedBall (0 : ℂ) r, ‖L ζ - L ζ'‖ ≤ M₁ * ‖ζ - ζ'‖ := by
  set a := q.coeff 0 with ha
  have hq0 : q.eval 0 = a := (coeff_zero_eq_eval_zero q).symm
  -- the disc
  have hcont : ContinuousAt (fun ζ : ℂ => q.eval ζ / a) 0 := by fun_prop
  obtain ⟨r', hr'0, hr'⟩ := Metric.continuousAt_iff.1 hcont (1 / 2) (by norm_num)
  set r := r' / 2 with hr
  have hr0 : 0 < r := by positivity
  have hnear : ∀ ζ ∈ closedBall (0 : ℂ) r, ‖q.eval ζ / a - 1‖ ≤ 1 / 2 := by
    intro ζ hζ
    have h := hr' (x := ζ) ((mem_closedBall.1 hζ).trans_lt (by rw [hr]; linarith))
    rw [hq0, div_self hq, dist_eq_norm] at h
    exact h.le
  have hslit : ∀ ζ ∈ closedBall (0 : ℂ) r, q.eval ζ / a ∈ Complex.slitPlane := by
    intro ζ hζ
    refine Or.inl ?_
    have h := (Complex.abs_re_le_norm _).trans (hnear ζ hζ)
    rw [Complex.sub_re, Complex.one_re, abs_le] at h
    linarith [h.1]
  have hlow : ∀ ζ ∈ closedBall (0 : ℂ) r, ‖a‖ / 2 ≤ ‖q.eval ζ‖ := by
    intro ζ hζ
    have h1 : 1 / 2 ≤ ‖q.eval ζ / a‖ := by
      have h2 := norm_sub_norm_le (1 : ℂ) (q.eval ζ / a)
      rw [norm_one, norm_sub_rev] at h2
      linarith [hnear ζ hζ]
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 hq)] at h1
    linarith
  -- a bound for the derivative of `q`
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (f := fun ζ => q.derivative.eval ζ) (by fun_prop)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (mem_closedBall_self hr0.le))
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 hq
  set L : ℂ → ℂ := fun ζ => Complex.log (q.eval ζ / a) + Complex.log a with hL
  set M₁ := D / (‖a‖ / 2) with hM₁
  have hM₁0 : 0 ≤ M₁ := by positivity
  have hder : ∀ ζ ∈ closedBall (0 : ℂ) r,
      HasDerivWithinAt L (q.derivative.eval ζ / a / (q.eval ζ / a)) (closedBall 0 r) ζ := by
    intro ζ hζ
    exact ((((q.hasDerivAt ζ).div_const a).clog (hslit ζ hζ)).add_const _).hasDerivWithinAt
  have hLip : ∀ ζ ∈ closedBall (0 : ℂ) r, ∀ ζ' ∈ closedBall (0 : ℂ) r,
      ‖L ζ - L ζ'‖ ≤ M₁ * ‖ζ - ζ'‖ := by
    intro ζ hζ ζ' hζ'
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder (fun x hx => ?_)
      (convex_closedBall 0 r) hζ' hζ
    rw [div_div_div_cancel_right₀ hq, norm_div]
    exact div_le_div₀ hD0 (hD x hx) (by positivity) (hlow x hx)
  have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr0.le
  refine ⟨L, r, M₁ * r + ‖Complex.log a‖, M₁, hr0, by positivity, hM₁0, fun ζ hζ => ?_,
    fun ζ hζ => ?_, hLip⟩
  · have hne : q.eval ζ / a ≠ 0 := Complex.slitPlane_ne_zero (hslit ζ hζ)
    rw [hL]
    simp only
    rw [Complex.exp_add, Complex.exp_log hne, Complex.exp_log hq, div_mul_cancel₀ _ hq]
  · have hL0 : L 0 = Complex.log a := by simp [hL, hq0, div_self hq]
    have h := hLip ζ hζ 0 h0mem
    rw [hL0, sub_zero] at h
    have h2 : ‖ζ‖ ≤ r := by simpa using hζ
    calc ‖L ζ‖ = ‖(L ζ - Complex.log a) + Complex.log a‖ := by rw [sub_add_cancel]
      _ ≤ ‖L ζ - Complex.log a‖ + ‖Complex.log a‖ := norm_add_le _ _
      _ ≤ M₁ * r + ‖Complex.log a‖ := by gcongr; exact h.trans (by gcongr)

/-- **Lemma 5.2** (`lem:roots`). -/
theorem exists_exp_roots (q : ℂ[X]) (hq : q.coeff 0 ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∃ b c₁ : ℝ, 0 < b ∧ 1 ≤ c₁ ∧ ∀ c : ℝ, c₁ ≤ c → ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      ∃ Z : Finset ℂ, Z.card = m ∧ ∀ ζ ∈ Z, ‖ζ‖ ≤ b / c ∧
        Complex.exp ((σ : ℂ) * c * ζ) = q.eval ζ := by
  obtain ⟨L, r, M₀, M₁, hr0, hM₀, hM₁, hexp, hbd, hLip⟩ := exists_log_branch q hq
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set b := M₀ + 2 * Real.pi * m with hb
  have hb0 : 0 < b := by positivity
  refine ⟨b, max 1 (max (b / r) (2 * M₁)), hb0, le_max_left _ _, fun c hc σ hσ => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc2 : b / r ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc3 : 2 * M₁ ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := by linarith
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hσ2 : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσn : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hbr : b / c ≤ r := by rwa [div_le_iff₀ hc0, mul_comm, ← div_le_iff₀ hr0]
  set Ψ : ℕ → ℂ → ℂ := fun j ζ => σ * (L ζ + 2 * Real.pi * j * Complex.I) / c with hΨ
  have hΨn : ∀ j < m, ∀ ζ ∈ closedBall (0 : ℂ) r, ‖Ψ j ζ‖ ≤ b / c := by
    intro j hj ζ hζ
    have h1 : ‖(2 * Real.pi * j * Complex.I : ℂ)‖ = 2 * Real.pi * j := by
      simp [abs_of_pos Real.pi_pos]
    have h2 : (j : ℝ) ≤ m := by exact_mod_cast hj.le
    simp only [hΨ]
    rw [norm_div, norm_mul, hσn, one_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [h1, hb]
    gcongr
    exact hbd ζ hζ
  have hfix : ∀ j < m, ∃ ζ, ‖ζ‖ ≤ b / c ∧ ζ ∈ closedBall (0 : ℂ) r ∧ Ψ j ζ = ζ := by
    intro j hj
    have hmaps : Set.MapsTo (Ψ j) (closedBall 0 r) (closedBall 0 r) := fun ζ hζ => by
      simpa using (hΨn j hj ζ hζ).trans hbr
    have hcontr : ContractingWith (1 / 2) (hmaps.restrict (Ψ j) _ _) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply,
        Set.MapsTo.val_restrict_apply, dist_eq_norm, dist_eq_norm]
      have h1 : Ψ j x - Ψ j y = σ * (L x - L y) / c := by simp only [hΨ]; ring
      rw [h1, norm_div, norm_mul, hσn, one_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le,
        div_le_iff₀ hc0]
      have h2 := hLip x x.2 y y.2
      have h3 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
      rw [h3]
      nlinarith [norm_nonneg ((x : ℂ) - y)]
    obtain ⟨y, hy, hyf, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
      hmaps hcontr (mem_closedBall_self hr0.le) (edist_ne_top _ _)
    refine ⟨y, ?_, hy, hyf⟩
    have := hΨn j hj y hy
    rwa [hyf] at this
  choose! z hz1 hz2 hz3 using hfix
  -- the equation behind the fixed point
  have hz4 : ∀ j < m, (σ : ℂ) * c * z j = L (z j) + 2 * Real.pi * j * Complex.I := by
    intro j hj
    have h := hz3 j hj
    simp only [hΨ] at h
    rw [div_eq_iff hcC] at h
    linear_combination (-(σ : ℂ)) * h + (L (z j) + 2 * Real.pi * j * Complex.I) * hσ2
  refine ⟨(Finset.range m).image z, ?_, fun ζ hζ => ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j hj k hk hjk
    have hj' := hz4 j (by simpa using hj)
    have hk' := hz4 k (by simpa using hk)
    rw [hjk, hk'] at hj'
    have h1 := add_left_cancel hj'
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h3 : (2 * Real.pi * Complex.I : ℂ) * k = (2 * Real.pi * Complex.I : ℂ) * j := by
      linear_combination h1
    exact_mod_cast (mul_left_cancel₀ h2 h3).symm
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hζ
    have hj' : j < m := Finset.mem_range.1 hj
    refine ⟨hz1 j hj', ?_⟩
    rw [hz4 j hj', Complex.exp_add, hexp _ (hz2 j hj'),
      show (2 * Real.pi * j * Complex.I : ℂ) = j * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]

end TwoSided
