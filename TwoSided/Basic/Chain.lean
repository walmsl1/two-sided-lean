/-
TwoSided/Basic/Chain.lean — the position of a vector along the chain of a block.

Paper labels: `subsec:blocks` (Section 2.1).

  Section 2.1. "[…] two facts about the position of a vector along the chain […]. First,
     ker t^k = ran t^{d-k}   (0 ≤ k ≤ d),
  because both spaces are spanned by the last k vectors of the chain. Second, every nonzero vector v ∈ K has an
  order, the number k < d with v ∈ ran t^k ∖ ran t^{k+1}, and then
     {t^j p(t)v : p ∈ ℂ[z]} = ran t^{k+j}   (j ≥ 0).
  Indeed, v = t^k g(t)e for a polynomial g with g(0) ≠ 0, and g(t) is invertible, with an inverse which is a
  polynomial in t."

Lean. `IsBlock.ker_pow_eq_range`; `IsBlock.existsUnique_order`; `IsBlock.setOf_pow_aeval_eq_range`.
Route. Every vector is `g(t)e`, and `g(t)e = 0` if and only if `z^d` divides `g` (`IsBlock.aeval_apply_eq_zero_iff`).
Both facts are then statements about divisibility by powers of `z`. `‖e‖ = 1` is not used.
-/
import TwoSided.Basic.Estimates

open Polynomial

noncomputable section

namespace InvSubset

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ}

/-- Every vector of a block is `g(t)e` for a polynomial `g`. -/
theorem IsBlock.exists_aeval_apply (hb : IsBlock t e d) (v : K) : ∃ g : ℂ[X], aeval t g e = v := by
  have hv : v ∈ Submodule.span ℂ (Set.range fun i : Fin d => (t ^ (i : ℕ)) e) := by
    rw [hb.2.2.2]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨X ^ (i : ℕ), by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, rfl⟩ := hx; obtain ⟨h, rfl⟩ := hy; exact ⟨g + h, by simp⟩
  | smul a x _ hx => obtain ⟨g, rfl⟩ := hx; exact ⟨a • g, by simp⟩

/-- `h(t)` vanishes if `z^d` divides `h`. -/
theorem IsBlock.aeval_eq_zero_of_dvd (hb : IsBlock t e d) {h : ℂ[X]} (hd : X ^ d ∣ h) : aeval t h = 0 := by
  obtain ⟨q, rfl⟩ := hd
  rw [map_mul, map_pow, aeval_X, hb.2.2.1, zero_mul]

/-- `g(t)e = 0` if and only if `z^d` divides `g`. -/
theorem IsBlock.aeval_apply_eq_zero_iff (hb : IsBlock t e d) (g : ℂ[X]) :
    aeval t g e = 0 ↔ X ^ d ∣ g := by
  refine ⟨fun h => ?_, fun h => by rw [hb.aeval_eq_zero_of_dvd h]; rfl⟩
  have hm : (X ^ d : ℂ[X]).Monic := monic_X_pow d
  have hdeg : (g %ₘ X ^ d).natDegree < d := by
    have := natDegree_modByMonic_lt g hm fun h1 => by
      have := congrArg natDegree h1
      rw [natDegree_X_pow, natDegree_one] at this
      exact absurd hb.1 (by omega)
    rwa [natDegree_X_pow] at this
  have h1 : aeval t (g %ₘ X ^ d) e = 0 := by
    have h2 := congrArg (fun q => aeval t q e) (modByMonic_add_div g (X ^ d))
    simp only [map_add, add_apply, h] at h2
    rwa [hb.aeval_eq_zero_of_dvd (dvd_mul_right _ _), zero_apply, add_zero] at h2
  refine (modByMonic_eq_zero_iff_dvd hm).1 (Polynomial.ext fun i => ?_)
  rw [coeff_zero]
  by_cases hi : i < d
  · rw [← hb.repr_aeval hdeg ⟨i, hi⟩, h1]; simp
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- `ran t^n ⊆ ran t^k` for `k ≤ n` -/
theorem range_pow_antitone (t : K →L[ℂ] K) {k n : ℕ} (h : k ≤ n) :
    LinearMap.range (t ^ n).toLinearMap ≤ LinearMap.range (t ^ k).toLinearMap := by
  rintro _ ⟨u, rfl⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(t ^ j) u, by rw [pow_add]; rfl⟩

/-- `g(t)e ∈ ran t^k` if and only if `z^k` divides `g`, for `k ≤ d`. -/
theorem IsBlock.aeval_apply_mem_range_iff (hb : IsBlock t e d) {k : ℕ} (hk : k ≤ d) (g : ℂ[X]) :
    aeval t g e ∈ LinearMap.range (t ^ k).toLinearMap ↔ X ^ k ∣ g := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨q, rfl⟩ := hb.exists_aeval_apply u
    have h1 : aeval t (g - X ^ k * q) e = 0 := by
      rw [map_sub, map_mul, map_pow, aeval_X, sub_apply, ← hu]
      exact sub_self _
    have h2 := (pow_dvd_pow X hk).trans ((hb.aeval_apply_eq_zero_iff _).1 h1)
    simpa using dvd_add h2 (dvd_mul_right (X ^ k) q)
  · rintro ⟨q, rfl⟩
    exact ⟨aeval t q e, by rw [map_mul, map_pow, aeval_X]; rfl⟩

/-- **Section 2.1, the first fact on the chain**: `ker t^k = ran t^{d-k}` for `k ≤ d`. -/
theorem IsBlock.ker_pow_eq_range (hb : IsBlock t e d) {k : ℕ} (hk : k ≤ d) :
    LinearMap.ker (t ^ k).toLinearMap = LinearMap.range (t ^ (d - k)).toLinearMap := by
  ext v
  obtain ⟨g, rfl⟩ := hb.exists_aeval_apply v
  rw [hb.aeval_apply_mem_range_iff (Nat.sub_le d k), LinearMap.mem_ker]
  have h1 : (t ^ k).toLinearMap (aeval t g e) = aeval t (X ^ k * g) e := by
    rw [map_mul, map_pow, aeval_X]; rfl
  rw [h1, hb.aeval_apply_eq_zero_iff]
  nth_rewrite 1 [← Nat.add_sub_cancel' hk]
  rw [pow_add]
  exact mul_dvd_mul_iff_left (pow_ne_zero k X_ne_zero)

/-- **Section 2.1, the order of a vector**: for `v ≠ 0` there is exactly one `k` with
`v ∈ ran t^k ∖ ran t^{k+1}`, and `k < d`. -/
theorem IsBlock.existsUnique_order (hb : IsBlock t e d) {v : K} (hv : v ≠ 0) :
    ∃! k : ℕ, k < d ∧ v ∈ LinearMap.range (t ^ k).toLinearMap ∧
      v ∉ LinearMap.range (t ^ (k + 1)).toLinearMap := by
  classical
  have hex : ∃ n, v ∉ LinearMap.range (t ^ (n + 1)).toLinearMap := by
    refine ⟨d, fun h => hv ?_⟩
    obtain ⟨u, hu⟩ := range_pow_antitone t (Nat.le_succ d) h
    rw [← hu, hb.2.2.1]; rfl
  have hk : v ∈ LinearMap.range (t ^ Nat.find hex).toLinearMap := by
    rcases h : Nat.find hex with _ | n
    · exact ⟨v, by rw [pow_zero]; rfl⟩
    · exact not_not.1 (Nat.find_min hex (m := n) (by omega))
  refine ⟨Nat.find hex, ⟨?_, hk, Nat.find_spec hex⟩, ?_⟩
  · by_contra h
    obtain ⟨u, hu⟩ := range_pow_antitone t (not_lt.1 h) hk
    exact hv (by rw [← hu, hb.2.2.1]; rfl)
  · rintro n ⟨_, h1, h2⟩
    refine le_antisymm ?_ (Nat.find_min' hex h2)
    by_contra h
    exact Nat.find_spec hex (range_pow_antitone t (not_le.1 h) h1)

/-- **Section 2.1, the second fact on the chain**: if `v ∈ ran t^k ∖ ran t^{k+1}`, then
`{t^j p(t)v : p ∈ ℂ[z]} = ran t^{k+j}` for every `j ≥ 0`. -/
theorem IsBlock.setOf_pow_aeval_eq_range (hb : IsBlock t e d) {v : K} {k : ℕ}
    (h1 : v ∈ LinearMap.range (t ^ k).toLinearMap)
    (h2 : v ∉ LinearMap.range (t ^ (k + 1)).toLinearMap) (j : ℕ) :
    {w : K | ∃ p : ℂ[X], (t ^ j) (aeval t p v) = w} =
      (LinearMap.range (t ^ (k + j)).toLinearMap : Set K) := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨g, rfl⟩ := hb.exists_aeval_apply u
  -- `g(0) ≠ 0`, and `g(t)` is invertible, with an inverse which is a polynomial in `t`
  have hg : ¬ X ∣ g := by
    rintro ⟨q, rfl⟩
    exact h2 ⟨aeval t q e, by rw [map_mul, aeval_X, pow_succ]; rfl⟩
  obtain ⟨a, b, hab⟩ : IsCoprime (X ^ d) g :=
    ((irreducible_X (R := ℂ)).coprime_iff_not_dvd.2 hg).pow_left
  have hinv : aeval t b * aeval t g = 1 := by
    have h := congrArg (aeval t) hab
    rwa [map_add, hb.aeval_eq_zero_of_dvd (dvd_mul_left _ _), zero_add, map_mul, map_one] at h
  ext w
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨aeval t p (aeval t g e), ?_⟩
    have h : t ^ (k + j) * aeval t p = t ^ j * (aeval t p * t ^ k) := by
      have := congrArg (aeval t) (show (X ^ (k + j) * p : ℂ[X]) = X ^ j * (p * X ^ k) by ring)
      simpa using this
    exact DFunLike.congr_fun h (aeval t g e)
  · rintro ⟨u, rfl⟩
    obtain ⟨q, rfl⟩ := hb.exists_aeval_apply u
    refine ⟨q * b, ?_⟩
    have h : t ^ j * (aeval t (q * b) * (t ^ k * aeval t g)) = t ^ (k + j) * aeval t q := by
      have := congrArg (aeval t)
        (show (X ^ j * (q * b * (X ^ k * g)) : ℂ[X]) = X ^ (k + j) * q * (b * g) by ring)
      simp only [map_mul, map_pow, aeval_X, hinv, mul_one] at this ⊢
      exact this
    exact DFunLike.congr_fun h e

end InvSubset
