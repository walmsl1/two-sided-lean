/-
TwoSided/Assembly.lean — the pieces put together: Theorem 1.1 without hypotheses.

Paper labels: `thm:main` (Theorem 1.1), `thm:normtower` (Theorem 3.2), `one:prop:nrs` (Proposition 4.5),
`lem:seplevel` (Lemma 4.6), `one:cor:P` (Corollary 4.10), `lem:lognil` (Lemma 5.4), `lem:convlevel` (Lemma 5.7),
`one:prop:convform` (Proposition 5.9), `sec:towers` (Section 3), `sec:step` (Section 4),
`sec:conversion` (Section 5), `sec:proof` (Section 6).

  Theorem 1.1. "Let 0 < θ ≤ 1. There are a quasinilpotent operator T on ℓ² with ‖T‖ ≤ θ and a bounded bilinear
  form β ≠ 0 on ℓ² such that
   (i) every nonzero vector of ℓ² is hypercyclic for e^T, e^{−T}, (e^T)*, and (e^{−T})*;
   (ii) β(Tx,y) = β(x,Ty) for all x, y ∈ ℓ².
  Consequently e^T is invertible with spectrum {1}, e^T and e^{−T} are strongly hypercyclic, neither e^T ⊕ e^T
  nor e^{−T} ⊕ e^{−T} has a cyclic vector, and neither e^T nor e^{−T} is weakly mixing or satisfies the
  Hypercyclicity Criterion."

Section 6 is proved from three propositions, which say what it uses of Sections 3, 4 and 5. Each is quoted from
the paper in the file that defines it, and each is a theorem here:
* `towerTheorem : TowerTheorem`, Theorem 3.2 (`TwoSided/Tower/TowerTheorem.lean`);
* `sepStepExists : SepStepExists`, Corollary 4.10 with Proposition 4.5 and Lemma 4.6 (`TwoSided/Step/SepStep.lean`);
* `convStepExists : ConvStepExists`, Proposition 5.9 with Lemma 5.7 (`TwoSided/Conv/ConvStep.lean`), from Lemma 5.4
  (`logNilSpec`, in `TwoSided/Conv/LogNil.lean`).
Then `mainTheorem : MainTheorem` is `mainTheorem_of_steps` of `TwoSided/Main/Theorem.lean` applied to them.
-/
import TwoSided.Tower.Limit
import TwoSided.Tower.Hypercyclic
import TwoSided.Tower.TowerTheorem
import TwoSided.Step.Exists
import TwoSided.Step.SepLevel
import TwoSided.Conv.LogNil
import TwoSided.Conv.StepForm
import TwoSided.Main.Theorem

namespace TwoSided

/-- **Theorem 3.2** (`thm:normtower`), as Section 6 uses it. -/
theorem towerTheorem : TowerTheorem := by
  intro 𝔗
  obtain ⟨ι, hι⟩ := 𝔗.exists_embedding
  obtain ⟨T, hT⟩ := NTower.exists_isLimit hι
  exact ⟨ι, hι, hι.dense_iUnion, T, hT.tendsto, hT.norm_le_add, fun _ hx => hT.isCyclic hι hx,
    fun hq _ hx => hT.isHypercyclic hι (hT.convBound hι) hq hx, fun ⟨_, _, h⟩ => hT.spectrum_eq h⟩

/-- **Corollary 4.10** (`one:cor:P`) with Proposition 4.5 and Lemma 4.6: there is a separation level over every
block with a form. -/
theorem sepStepExists : SepStepExists := by
  intro A τ δ ht hτ0 hτ hδ
  obtain ⟨p, rfl, -, ε, hε, hΓ, β, hβ, hnorm, hcompat⟩ :=
    exists_step_with_form A.isBlock A.e_norm ht hτ0 hτ hδ A.bal
  exact ⟨p.toFLevel hε β hβ, p.sepStep hε hΓ hβ hnorm hcompat⟩

/-- **Proposition 5.9** (`one:prop:convform`) with Lemma 5.7: there is a conversion level over every block with a
form. -/
theorem convStepExists : ConvStepExists := convStepExists_of logNilSpec

/-- **Theorem 1.1** (`thm:main`). -/
theorem mainTheorem : MainTheorem :=
  mainTheorem_of_steps sepStepExists convStepExists towerTheorem

end TwoSided
