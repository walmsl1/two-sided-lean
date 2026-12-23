/-
TwoSided/Step/Joining.lean — joining the chains of `x` to one chain of `S = x + εΓ`.

Paper labels: `lem:joining` (Lemma 4.1), `subsec:step` (Section 4.1), `one:lem:normalform` (Lemma 4.8).

Paper (`two_sided.tex`), Section 4.1, Lemma 4.1: "Let d,D' ≥ 1 be integers, and let x and y be linear maps
on a complex vector space with a basis (f_{ij})_{0≤i<d, 0≤j<D'} such that

  x f_{ij} = f_{i+1,j},   y f_{ij} = f_{i,j+1},   where f_{d,j} = f_{i,D'} = 0.

Let Γ be the linear map with Γf_{d-1,j} = f_{0,j+1} and Γf_{ij} = 0 for i < d-1. Then for every number
ε ≠ 0 the map S = x + εΓ satisfies

  S^{i+dj} f_{00} = ε^j f_{ij} (0 ≤ i < d, 0 ≤ j < D'),   S^{dD'} = 0,   S^d = ε y.

In particular, S is nilpotent with the cyclic vector f_{00}."

Lean.
* The basis is `b : Basis (Fin d × Fin D') ℂ V`, and `extBasis b i j` is `f_{ij}` for all `i j : ℕ`, with the
  value `0` if `i ≥ d` or `j ≥ D'`: this is the paper's "where f_{d,j} = f_{i,D'} = 0".
* `joinMap b` is `Γ`. It depends on the basis only.
* `IsChainPair b x y` is the hypothesis on `x` and `y`.
* The assertions are `joining_pow_apply`, `joining_pow_mul`, `joining_pow`, `joining_span`.
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open Module

noncomputable section

namespace TwoSided

namespace Step

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {d D' : ℕ}

/-- The vectors `f_{ij}` for all `i, j ≥ 0`, with `f_{ij} = 0` if `i ≥ d` or `j ≥ D'`. -/
def extBasis (b : Basis (Fin d × Fin D') ℂ V) (i j : ℕ) : V :=
  if h : i < d ∧ j < D' then b (⟨i, h.1⟩, ⟨j, h.2⟩) else 0

@[simp] theorem extBasis_coe (b : Basis (Fin d × Fin D') ℂ V) (i : Fin d) (j : Fin D') :
    extBasis b i j = b (i, j) := by
  simp [extBasis]

theorem extBasis_of_le_left (b : Basis (Fin d × Fin D') ℂ V) {i : ℕ} (hi : d ≤ i) (j : ℕ) :
    extBasis b i j = 0 :=
  dite_eq_right fun h => absurd h.1 (not_lt.2 hi)

theorem extBasis_of_le_right (b : Basis (Fin d × Fin D') ℂ V) (i : ℕ) {j : ℕ} (hj : D' ≤ j) :
    extBasis b i j = 0 :=
  dite_eq_right fun h => absurd h.2 (not_lt.2 hj)

/-- The map `Γ` of Lemma 4.1: `Γf_{d-1,j} = f_{0,j+1}` and `Γf_{ij} = 0` for `i < d-1`. -/
def joinMap (b : Basis (Fin d × Fin D') ℂ V) : V →ₗ[ℂ] V :=
  b.constr ℂ fun ij => if (ij.1 : ℕ) + 1 = d then extBasis b 0 (ij.2 + 1) else 0

/-- `Γf_{ij} = 0` for `i < d-1`. -/
theorem joinMap_of_lt (b : Basis (Fin d × Fin D') ℂ V) {i : ℕ} (hi : i + 1 < d) (j : ℕ) :
    joinMap b (extBasis b i j) = 0 := by
  by_cases hj : j < D'
  · rw [extBasis, dite_eq_left ⟨by omega, hj⟩, joinMap, Basis.constr_basis, ite_eq_right (by simpa using hi.ne)]
  · rw [extBasis_of_le_right b i (not_lt.1 hj), map_zero]

/-- `Γf_{d-1,j} = f_{0,j+1}`. -/
theorem joinMap_last (b : Basis (Fin d × Fin D') ℂ V) {i : ℕ} (hi : i + 1 = d) (j : ℕ) :
    joinMap b (extBasis b i j) = extBasis b 0 (j + 1) := by
  by_cases hj : j < D'
  · rw [extBasis, dite_eq_left ⟨by omega, hj⟩, joinMap, Basis.constr_basis, ite_eq_left (by simpa using hi)]
  · rw [extBasis_of_le_right b i (not_lt.1 hj), map_zero, extBasis_of_le_right b 0 (by omega)]

/-- The hypothesis of Lemma 4.1: `x f_{ij} = f_{i+1,j}` and `y f_{ij} = f_{i,j+1}`, where
`f_{d,j} = f_{i,D'} = 0`. -/
structure IsChainPair (b : Basis (Fin d × Fin D') ℂ V) (x y : V →ₗ[ℂ] V) : Prop where
  x_apply : ∀ i j, i < d → j < D' → x (extBasis b i j) = extBasis b (i + 1) j
  y_apply : ∀ i j, i < d → j < D' → y (extBasis b i j) = extBasis b i (j + 1)

namespace IsChainPair

variable {b : Basis (Fin d × Fin D') ℂ V} {x y : V →ₗ[ℂ] V}

/-- `x f_{ij} = f_{i+1,j}` for all `i, j ≥ 0`. -/
theorem x_ext (h : IsChainPair b x y) (i j : ℕ) : x (extBasis b i j) = extBasis b (i + 1) j := by
  by_cases hi : i < d
  · by_cases hj : j < D'
    · exact h.x_apply i j hi hj
    · rw [extBasis_of_le_right b i (not_lt.1 hj), map_zero, extBasis_of_le_right b _ (not_lt.1 hj)]
  · rw [extBasis_of_le_left b (not_lt.1 hi), map_zero, extBasis_of_le_left b (by omega)]

/-- `y f_{ij} = f_{i,j+1}` for all `i, j ≥ 0`. -/
theorem y_ext (h : IsChainPair b x y) (i j : ℕ) : y (extBasis b i j) = extBasis b i (j + 1) := by
  by_cases hi : i < d
  · by_cases hj : j < D'
    · exact h.y_apply i j hi hj
    · rw [extBasis_of_le_right b i (not_lt.1 hj), map_zero, extBasis_of_le_right b _ (by omega)]
  · rw [extBasis_of_le_left b (not_lt.1 hi), map_zero, extBasis_of_le_left b (not_lt.1 hi)]

/-- `S f_{ij} = f_{i+1,j}` for `i < d-1`. -/
theorem S_of_lt (h : IsChainPair b x y) (ε : ℂ) {i : ℕ} (hi : i + 1 < d) (j : ℕ) :
    (x + ε • joinMap b) (extBasis b i j) = extBasis b (i + 1) j := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, joinMap_of_lt b hi, smul_zero, add_zero, h.x_ext]

/-- `S f_{d-1,j} = ε f_{0,j+1}`. -/
theorem S_last (h : IsChainPair b x y) (ε : ℂ) {i : ℕ} (hi : i + 1 = d) (j : ℕ) :
    (x + ε • joinMap b) (extBasis b i j) = ε • extBasis b 0 (j + 1) := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, joinMap_last b hi, h.x_ext,
    extBasis_of_le_left b hi.ge, zero_add]

/-- **Lemma 4.1**, first identity: `S^{i+dj} f_{00} = ε^j f_{ij}` for `i < d` and every `j ≥ 0` (both sides
vanish for `j ≥ D'`). It holds for `ε = 0` as well. -/
theorem joining_pow_apply (h : IsChainPair b x y) (ε : ℂ) {i : ℕ} (hi : i < d) (j : ℕ) :
    ((x + ε • joinMap b) ^ (i + d * j)) (extBasis b 0 0) = ε ^ j • extBasis b i j := by
  induction j generalizing i with
  | zero =>
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show i + 1 + d * 0 = (i + d * 0) + 1 by ring, pow_succ', Module.End.mul_apply,
        ih (by omega), map_smul, h.S_of_lt ε hi]
  | succ j ihj =>
    induction i with
    | zero =>
      rw [show 0 + d * (j + 1) = ((d - 1) + d * j) + 1 by rw [mul_add]; omega, pow_succ',
        Module.End.mul_apply, ihj (by omega), map_smul, h.S_last ε (by omega), smul_smul, pow_succ]
    | succ i ih =>
      rw [show i + 1 + d * (j + 1) = (i + d * (j + 1)) + 1 by ring, pow_succ', Module.End.mul_apply,
        ih (by omega), map_smul, h.S_of_lt ε hi]

/-- **Lemma 4.1**, third identity: `S^d = ε y`. -/
theorem joining_pow (h : IsChainPair b x y) {ε : ℂ} (hε : ε ≠ 0) :
    (x + ε • joinMap b) ^ d = ε • y := by
  refine b.ext fun ⟨i, j⟩ => ?_
  rw [← extBasis_coe, LinearMap.smul_apply, h.y_ext]
  have h1 := h.joining_pow_apply ε i.2 j
  have h2 := h.joining_pow_apply ε i.2 (j + 1)
  rw [show (i : ℕ) + d * (j + 1) = d + (i + d * j) by ring, pow_add, Module.End.mul_apply, h1, map_smul,
    pow_succ, mul_smul] at h2
  exact smul_right_injective V (pow_ne_zero _ hε) h2

/-- **Lemma 4.1**, second identity: `S^{dD'} = 0`. -/
theorem joining_pow_mul (h : IsChainPair b x y) {ε : ℂ} (hε : ε ≠ 0) :
    (x + ε • joinMap b) ^ (d * D') = 0 := by
  have hy (n i j : ℕ) : (y ^ n) (extBasis b i j) = extBasis b i (j + n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, h.y_ext, add_assoc]
  rw [pow_mul, h.joining_pow hε, smul_pow]
  refine b.ext fun ⟨i, j⟩ => ?_
  rw [← extBasis_coe, LinearMap.smul_apply, hy, extBasis_of_le_right b _ (by omega), smul_zero,
    LinearMap.zero_apply]

/-- **Lemma 4.1**, last sentence: `f_{00}` is cyclic for `S`; the vectors `S^k f_{00}`, `k < dD'`, span. -/
theorem joining_span (h : IsChainPair b x y) {ε : ℂ} (hε : ε ≠ 0) :
    Submodule.span ℂ (Set.range fun k : Fin (d * D') =>
      ((x + ε • joinMap b) ^ (k : ℕ)) (extBasis b 0 0)) = ⊤ := by
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have hk : (i : ℕ) + d * j < d * D' := by
    calc (i : ℕ) + d * j < d + d * j := by omega
      _ = d * (j + 1) := by ring
      _ ≤ d * D' := Nat.mul_le_mul_left _ j.2
  have h1 := h.joining_pow_apply ε i.2 j
  have h2 : b (i, j) = (ε ^ (j : ℕ))⁻¹ •
      ((x + ε • joinMap b) ^ ((i : ℕ) + d * j)) (extBasis b 0 0) := by
    rw [h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hε), one_smul, extBasis_coe]
  rw [h2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hk⟩, rfl⟩)

end IsChainPair

end Step

end TwoSided
