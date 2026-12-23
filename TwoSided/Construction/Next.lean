/-
TwoSided/Construction/Next.lean — the choices at one level, and the recursion over the levels.

Paper labels: `subsec:construction` (Section 6.1), `lem:istower` (Lemma 6.1), `eq:budget` (6.1),
`one:cor:P` (Corollary 4.10), `one:prop:nrs` (Proposition 4.5), `one:prop:convform` (Proposition 5.9),
`def:expconv` (Definition 5.1), `sec:step` (Section 4), `sec:conversion` (Section 5).

  Lemma 6.1, first sentence. "The construction of Section 6.1 can be carried out at every level, and
  ‖t_n‖ ≤ θ(1 − 2^{−n}) for every n."

  Proof, "The choices". "We show by induction on n that ‖t_n‖ ≤ θ(1 − 2^{−n}) and that the level n can be carried
  out. For n = 0 the inequality holds, because t_0 = 0. […] Every number in (6.1) is positive and is known at the
  level n, so τ_{n+1} > 0 is defined, and τ_{n+1} ≤ θ2^{−n−1} ≤ 1. If n is even, then ‖t_n‖ < 1 and
  τ_{n+1} ≤ θ2^{−n−1} ≤ 1 − θ(1 − 2^{−n}) ≤ 1 − ‖t_n‖, so Corollary 4.10 applies, and by Proposition 4.5(a)
  ‖t_{n+1}‖ ≤ ‖t_n ⊗ I_{D'}‖ + τ_{n+1} = ‖t_n‖ + τ_{n+1}. If n is odd, then ‖t_n‖ ≤ 1, q_n(0) ≠ 0, and
  τ_{n+1} ∈ (0,1], so Proposition 5.9 applies, and by (X1) ‖t_{n+1}‖ ≤ ‖Jt_nJ*‖ + τ_{n+1} = ‖t_n‖ + τ_{n+1}. In both
  cases ‖t_{n+1}‖ ≤ θ(1 − 2^{−n}) + θ2^{−n−1} = θ(1 − 2^{−n−1})."

Lean: `exists_next` is the induction step, for one level; `Params.levelSeq` is the recursion, by choice;
`Params.lev n` are the data of the level `n` and `Params.stp n` is the step from `n` to `n + 1`.
-/
import TwoSided.Construction.Level
import TwoSided.Sanity

open Polynomial ContinuousLinearMap

noncomputable section

namespace TwoSided

open InvSubset

/-- **The choices at the level `n` can be made**, and `‖t_{n+1}‖ ≤ θ(1 − 2^{−n−1})`. -/
theorem exists_next (hSep : SepStepExists) (hConv : ConvStepExists) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {q : ℂ[X]} (hq : q.coeff 0 ≠ 0) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) (S : State)
    (hS : S.Good θ n) :
    ∃ S' : State, S'.Good θ (n + 1) ∧ Nonempty (LStep q σ n (S.tau θ n) (delta n) S S') := by
  have hτ := hS.tau_pos hθ
  by_cases hn : Even n
  · obtain ⟨B, ⟨s⟩⟩ := hSep S.A (S.tau θ n) (delta n) (hS.norm_lt_one hθ hθ1) hτ
      (hS.tau_le_one_sub hθ hθ1) (delta_pos n)
    exact ⟨S.nextSep n B s.μ, ⟨hS.norm_next s.norm_le, lt_min hS.μb_pos s.μ_pos,
      lt_min hS.M_pos (ownBound_pos _ _), min_le_right _ _⟩, ⟨LStep.ofSep s hτ hn q σ⟩⟩
  · obtain ⟨B, ⟨s⟩⟩ := hConv S.A q σ (S.tau θ n) (delta n) 1 (hS.norm_le_one hθ hθ1) hq hσ hτ
      (State.tau_le_one hθ hθ1) (delta_pos n) le_rfl
    -- `‖t_{n+1}‖ ≤ ‖Jt_nJ*‖ + τ_{n+1} ≤ ‖t_n‖ + τ_{n+1}`, by (X1)
    have h1 : ‖B.t‖ ≤ ‖S.A.t‖ + S.tau θ n := by
      have h2 : ‖B.t - conjHom s.J S.A.t‖ ≤ S.tau θ n := s.holdsX.X1
      have h3 := norm_conjHom_le s.J S.A.t
      have h4 := norm_le_norm_add_norm_sub' B.t (conjHom s.J S.A.t)
      linarith
    have h5 := hS.norm_next h1
    have h6 : ‖B.t‖ ≤ 1 := h5.trans
      ((mul_le_of_le_one_right hθ.le (sub_le_self _ (by positivity))).trans hθ1)
    have hc : (0 : ℝ) < s.c := by exact_mod_cast s.c_ge
    exact ⟨S.nextConv n B (S.tau θ n) s.c, ⟨h5, hS.μb_pos,
      lt_min (lt_min hS.M_pos (by positivity)) (ownBound_pos _ _), min_le_right _ _⟩,
      ⟨LStep.ofConv s hτ h6 hn⟩⟩

/-- The data of the level `0`: `(K_0,t_0,e_0) = (ℂ,0,1)`, `β_0(a,b) = ab`, `μ̄_0 = 1`. -/
def baseState : State where
  A := baseLevel
  μb := 1
  M := ownBound 0 baseLevel

theorem baseState_good (θ : ℝ) : baseState.Good θ 0 where
  norm_t := by
    change ‖(0 : ℂ →L[ℂ] ℂ)‖ ≤ _
    simp
  μb_pos := one_pos
  M_pos := ownBound_pos _ _
  M_own := le_rfl

/-- What is fixed before the construction: `θ`, and the pairs `(q_n, σ_n)`; and what Sections 4 and 5 give. -/
structure Params where
  sepStep : SepStepExists
  convStep : ConvStepExists
  θ : ℝ
  θ_pos : 0 < θ
  θ_le_one : θ ≤ 1
  x : ℕ → ℂ[X] × ℤ
  x_mem : ∀ n, x n ∈ TargetPairs

namespace Params

variable (P : Params)

theorem exists_next (n : ℕ) (S : State) (hS : S.Good P.θ n) :
    ∃ S' : State, S'.Good P.θ (n + 1) ∧
      Nonempty (LStep (P.x n).1 (P.x n).2 n (S.tau P.θ n) (delta n) S S') :=
  TwoSided.exists_next P.sepStep P.convStep P.θ_pos P.θ_le_one (P.x_mem n).2.1 (P.x_mem n).2.2 n S hS

/-- The sequence of the levels, by recursion with choice. -/
def levelSeq : ∀ n, {S : State // S.Good P.θ n}
  | 0 => ⟨baseState, baseState_good P.θ⟩
  | n + 1 =>
    ⟨(P.exists_next n (levelSeq n).1 (levelSeq n).2).choose,
      (P.exists_next n (levelSeq n).1 (levelSeq n).2).choose_spec.1⟩

/-- The data of the level `n`. -/
def lev (n : ℕ) : State := (P.levelSeq n).1

/-- `‖t_n‖ ≤ θ(1 − 2^{−n})`, among others. -/
theorem lev_good (n : ℕ) : (P.lev n).Good P.θ n := (P.levelSeq n).2

/-- `τ_{n+1}` of (6.1). -/
def tauNext (n : ℕ) : ℝ := (P.lev n).tau P.θ n

/-- The step from the level `n` to the level `n + 1`. -/
def stp (n : ℕ) :
    LStep (P.x n).1 (P.x n).2 n (P.tauNext n) (delta n) (P.lev n) (P.lev (n + 1)) :=
  (P.exists_next n (P.levelSeq n).1 (P.levelSeq n).2).choose_spec.2.some

end Params

end TwoSided
