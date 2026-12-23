/-
TSSolution.lean — the proof of the declaration of `TSChallenge.lean`, from the development. Theorem 1.1 is
`TwoSided.mainTheorem` in `TwoSided/Assembly.lean`. For the tool Comparator, with `comparator.json`.

Paper labels: `thm:main` (Theorem 1.1).
-/
import TSStatement
import TwoSided.Assembly

namespace TSSolution

open TwoSided

/-- **Theorem 1.1.** The statement is `TwoSided.MainTheorem` in `TSStatement.lean`. -/
theorem mainTheorem : MainTheorem :=
  TwoSided.mainTheorem

end TSSolution
