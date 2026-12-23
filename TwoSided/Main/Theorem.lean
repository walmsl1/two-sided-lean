/-
TwoSided/Main/Theorem.lean — Theorem 1.1, from what Sections 3, 4 and 5 deliver.

Paper labels: `thm:main` (Theorem 1.1), `subsec:mainproof` (Section 6.2), `lem:istower` (Lemma 6.1),
`thm:normtower` (Theorem 3.2), `lem:limitform` (Lemma 2.4), `eq:tw-iota` (3.4), `sec:towers` (Section 3),
`sec:step` (Section 4), `sec:conversion` (Section 5), `subsec:limit` (Section 3.3), `eq:budget` (6.1),
`one:cor:P` (Corollary 4.10), `one:prop:nrs` (Proposition 4.5), `lem:seplevel` (Lemma 4.6),
`one:prop:convform` (Proposition 5.9), `lem:convlevel` (Lemma 5.7).

  Theorem 1.1. "Let 0 < θ ≤ 1. There are a quasinilpotent operator T on ℓ² with ‖T‖ ≤ θ and a bounded bilinear
  form β ≠ 0 on ℓ² such that
   (i) every nonzero vector of ℓ² is hypercyclic for e^T, e^{−T}, (e^T)*, and (e^{−T})*;
   (ii) β(Tx,y) = β(x,Ty) for all x, y ∈ ℓ².
  Consequently e^T is invertible with spectrum {1}, e^T and e^{−T} are strongly hypercyclic, neither e^T ⊕ e^T
  nor e^{−T} ⊕ e^{−T} has a cyclic vector, and neither e^T nor e^{−T} is weakly mixing or satisfies the
  Hypercyclicity Criterion."

  Section 6.2. "Let T be the limit operator of the tower of Lemma 6.1 (Theorem 3.2(a)). Since t̂_0^{d_0} = 0 and
  d_0 = 1, we have t̂_0 = 0, and therefore ‖T‖ ≤ ‖t̂_0‖ + τ̃_0 = Σ_{j≥1} τ_j ≤ θ, by the first number in (6.1). By
  Theorem 3.2(e), T is quasinilpotent, and by Theorem 3.2(d) every nonzero vector of ℓ² is hypercyclic for e^T,
  e^{−T}, (e^T)*, and (e^{−T})*. This is (i).
  The form. […] So the hypotheses of Lemma 2.4 hold for H = ℓ² and the embeddings ι_n of Section 3.3: every β_n is
  balanced for t_n, the isometries ι_n satisfy ι_{n+1}V_n = ι_n by (3.4), the union of the spaces ι_nK_n is dense in
  ℓ², and the operators ι_nt_nι_n* converge strongly to T (Theorem 3.2(a)). By this lemma and the remark after it,
  applied with n = 0 and x = y = e_0, there is a bounded bilinear form β ≠ 0 on ℓ² which is balanced for T. This is
  (ii)." "The consequences" are `consequences` in `TwoSided/Main/Consequences.lean`.

Lean: `mainTheorem_of_steps`. Its three hypotheses are the propositions `SepStepExists`, `ConvStepExists`
and `TowerTheorem`, which `TwoSided/Assembly.lean` proves. The proof is the paper's, in its order.
-/
import TSStatement
import TwoSided.Tower.TowerTheorem
import TwoSided.Construction.Forms
import TwoSided.Main.Consequences
import InvSubset.IH.Forms.LimitApprox

open Polynomial ContinuousLinearMap NormedSpace Filter Topology

noncomputable section

namespace TwoSided

open InvSubset

/-- **Theorem 1.1** (`thm:main`), from Corollary 4.10 with Proposition 4.5 and Lemma 4.6 (`SepStepExists`), from
Proposition 5.9 with Lemma 5.7 (`ConvStepExists`), and from Theorem 3.2 (`TowerTheorem`). -/
theorem mainTheorem_of_steps (hS : SepStepExists) (hC : ConvStepExists) (hT : TowerTheorem) :
    MainTheorem := by
  intro θ hθ hθ1
  -- the tower of Lemma 6.1
  obtain ⟨x, hx, hrich⟩ := exists_targets
  let P : Params := ⟨hS, hC, θ, hθ, hθ1, x, hx⟩
  -- its limit operator `T`
  obtain ⟨ι, hι, hdense, T, hlim, hnorm, -, hd, he⟩ := hT P.tower
  -- `‖T‖ ≤ ‖t_0‖ + τ̃_0 = τ̃_0 ≤ θ`
  have hTθ : ‖T‖ ≤ θ := by
    have h := hnorm 0
    rw [P.tower.t_zero, norm_zero, zero_add] at h
    exact h.trans P.tauTail_zero_le
  -- `T` is quasinilpotent, by Theorem 3.2(e); (i), by Theorem 3.2(d)
  have hquasi : spectrum ℂ T = {0} := he P.tower_quasi
  have hi := hd (P.richTargets hrich)
  -- (ii), by Lemma 2.4
  obtain ⟨β, hβ1, hβ2, hβ3, -⟩ := exists_limitForm_approx_of_formNorm_le P.tower.V ι hι.1 T P.tower.t
    hdense hlim P.forms P.forms_balanced hasSum_formErr.summable P.forms_compat (by norm_num)
    P.formNorm_forms_le
  have hβ0 : β ≠ 0 := by
    rintro rfl
    -- `|β(ι_0e_0, ι_0e_0) − 1| ≤ Σ_n ε_n ≤ 1/2`
    have h := hβ1 0 (P.tower.e 0) (P.tower.e 0)
    simp only [P.forms_zero, P.tower.e_norm 0, mul_one, zero_add, hasSum_formErr.tsum_eq] at h
    norm_num at h
  exact ⟨T, hquasi, hTθ, ⟨β, hβ0, ⟨_, hβ2⟩, hβ3⟩, hi,
    consequences hquasi (fun x hx => ⟨(hi x hx).1, (hi x hx).2.1⟩) hβ0 ⟨_, hβ2⟩ hβ3⟩

end TwoSided
