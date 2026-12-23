# Lean verification of "A Hilbert space counterexample to the invariant subset problem whose inverse is also a counterexample"

This is a Lean 4 project (Lean and Mathlib `v4.34.1`). "The paper" is the paper of that title by David Walmsley
(arXiv number: to be added). Its LaTeX source, `two_sided.tex`, is not part of this project. The paper is cited by LaTeX
label and number, for example `thm:main` (Theorem 1.1).

The project depends on the Lean project of the first paper, "An invertible Hilbert space counterexample to the invariant
subset problem which is not weakly mixing": the package `InvSubset`, at the release `v1.0` of
[walmsl1/invariant-subset-not-weakly-mixing-lean](https://github.com/walmsl1/invariant-subset-not-weakly-mixing-lean/tree/v1.0).
It is called "the first project" below.

## What is claimed

```lean
theorem TSSolution.mainTheorem : TwoSided.MainTheorem      -- Theorem 1.1
```

It is proved with no `sorry`, no `axiom` of our own and no assumed input. It uses only the three standard axioms of Lean:
`propext`, `Classical.choice` and `Quot.sound`.

`MainTheorem` is `thm:main` (Theorem 1.1): for every `θ` with `0 < θ ≤ 1` there are a quasinilpotent operator `T` on `ℓ²` with
`‖T‖ ≤ θ` and a bounded bilinear form `β ≠ 0`, balanced for `T`, such that every nonzero vector is hypercyclic for `e^T`, `e^{-T}`
and their adjoints; and the consequences that the theorem lists.

The five lemmas that the paper quotes without proof are proved: `lem:balanced` (Lemma 2.2), `lem:hankel` (Lemma 2.3) and
`lem:limitform` (Lemma 2.4) in the first project, and `lem:joining` (Lemma 4.1) and `lem:factors` (Lemma 4.2) here. The theorem of
Bès and Peris, which the paper cites in `subsec:mainproof` (Section 6.2), is not needed.

## What is not claimed

- `sec:remarks` (Section 7), and what the paper says about the literature.

## What you have to trust, and what you have to read

A proof assistant checks that the proofs prove the statements. It does not check that the statements say what the paper says.
For that a person has to read these files; nothing else matters for what is claimed.

| Read | For | Imports |
|---|---|---|
| `TSStatement.lean` | Theorem 1.1, one definition | `Statement` |
| [`Statement.lean` of the first project](https://github.com/walmsl1/invariant-subset-not-weakly-mixing-lean/blob/v1.0/Statement.lean) | the vocabulary: `ℓ²`, hypercyclic, cyclic, weakly mixing, the Hypercyclicity Criterion, strongly hypercyclic, balanced | Mathlib |
| `TSChallenge.lean` | the theorem with `sorry` in place of the proof | `TSStatement` |

After the first `lake` command below, the copy of `Statement.lean` that Lean uses is `.lake/packages/InvSubset/Statement.lean`. Its last
definition, `MainTheorem`, is the theorem of the first paper and is not used here.

You also trust the kernel of Lean, and the definitions of Mathlib that these files use (`ℓ²` as `lp`, continuous linear maps, the
adjoint, the spectrum, `NormedSpace.exp`, density). `TwoSided/Sanity.lean` has checks on the definitions; for example, that
`spectrum ℂ T = {0}` if and only if `‖T^n‖^{1/n} → 0`. `DEVIATIONS.md` lists every place where the form of a statement or the
route of a proof differs from the paper; its first part is about the statement of Theorem 1.1.

## How to check it

Install [elan](https://github.com/leanprover/elan). Then, in the root folder of this project:

```
lake exe cache get      # fetches the first project and compiled Mathlib; without it Mathlib is built from source, which takes hours
lake build
```

The build compiles the first project too, as far as it is needed. It must end with `Build completed successfully`. Among its
warnings, exactly one says ``declaration uses `sorry` ``, the one for `TSChallenge.lean`, which states the theorem and which nothing
imports. The other warnings are about deprecated names of Mathlib, unused variables and unused `simp` arguments; they do not bear on
what is proved. The axioms:

```
printf 'import TSSolution\n#print axioms TSSolution.mainTheorem\n' | lake env lean --stdin
```

The line must show `[propext, Classical.choice, Quot.sound]` and nothing else.

`.github/workflows/ci.yml` runs these steps on GitHub: it checks that the word `sorry` occurs as a proof in `TSChallenge.lean` only,
builds the project, and compares the line of axioms with the line above.

**Comparator** ([leanprover/comparator](https://github.com/leanprover/comparator), here at its version `v4.34.0`) checks that
`TSSolution.lean` proves exactly the statement of `TSChallenge.lean`, that only the permitted axioms are used, and that the proof is
accepted by the Lean kernel and by the independent kernel nanoda. The configuration is `comparator.json`. With `comparator`,
`lean4export`, `landrun` and `nanoda_bin` installed as its documentation describes:

```
lake env comparator comparator.json
```

It must end with "Your solution is okay!". If you do not trust the author of this project, follow the documentation of
Comparator on running it as an unprivileged user and before you build `TSSolution.lean`.

## Where things are

| Paper | Lean (under `TwoSided/`) |
|---|---|
| `sec:forms` (Section 2) | `Common`, `Basic/`, and the first project |
| `sec:towers` (Section 3) | `Tower/` |
| `sec:step` (Section 4) | `Step/` |
| `sec:conversion` (Section 5) | `Conv/` |
| `sec:proof` (Section 6) | `Construction/`, `Main/` |
| Theorem 1.1 | `Assembly`, and `TSSolution.lean` |

`Tower/TowerTheorem.lean`, `Step/SepStep.lean` and `Conv/ConvStep.lean` say what Section 6 uses of Sections 3, 4 and 5; `Assembly.lean`
proves it. A new file under `TwoSided/` is built without an edit of `lakefile.toml`.

## How the comments quote the paper

The comments quote only Sections 2 to 6 of the paper and the statement of Theorem 1.1; everything else is cited by label and
number. The labels and numbers were checked against the LaTeX source. Most files begin with the passages of the paper that they
prove. These are excerpts: `[…]` or `…` marks an omission, a cross-reference in parentheses may be left out, and the formulas are
transcribed into Unicode.

The operator `U_N` of the paper, the truncated shift on `ℂ^N`, is `truncShift N` in Lean, from the first project.

## Use of AI

The Lean development was written with the help of Claude (Anthropic). What Lean checks does not depend on who wrote the proofs;
what the statement files say has to be read by a person, as described above.

## License

Copyright 2026 David Walmsley. Released under the Apache License, Version 2.0; see `LICENSE`. Some proofs are adapted from
the first project, which has the same author and the same license; see `NOTICE`.
