# DEVIATIONS: where the Lean development does not follow the paper word for word

"The paper" is `two_sided.tex`, in its numbering and letters; `README.md` has its title. "The first paper" is the
one whose Lean project this project depends on, and "the first project" is that Lean project (package and namespace
`InvSubset`). This file lists every place where the *form of a statement* or the *proof route* in Lean differs from
the paper, so that the gap between what Lean checks and what the text says can be weighed item by item. No item
changes a statement of the paper, unless it says so.

The paper is cited by LaTeX label and number, for example `thm:main` (Theorem 1.1). A number that stands alone has
its label at another place in this file.

The headings TS-0 to TS-6 are the parts in which the development was written; each names its files, which lie under
`TwoSided/`. The last part, TS-7, put the pieces together (`Assembly.lean`, `TSSolution.lean`), and there is
nothing to list for it. The names of the items are stable, because Lean files refer to them; they are not
consecutive, and gaps carry no meaning. The names `C…` are used in two parts, so they are quoted with the part
("TS-6, C2").

## Statements (`TSStatement.lean`)

- **S1. Quasinilpotent** is `spectrum ℂ T = {0}`: `0` is the only point of the spectrum. This is equivalent to
  `‖T^n‖^{1/n} → 0`: `spectrum_eq_zero_iff_tendsto` in `TwoSided/Sanity.lean`. So nothing depends on which of the
  two is taken as the definition.
- **S2. `e^T`** is `NormedSpace.exp T` in the Banach algebra `L2 →L[ℂ] L2`. That it is the sum of `Σ_k T^k/k!` in
  the operator norm is `hasSum_exp` in `TwoSided/Basic/Exp.lean`.
- **S3. "`e^T` is invertible"** is stated by its inverse: `e^T e^{-T} = 1` and `e^{-T} e^T = 1`. This is more than
  the word "invertible" says, and it makes clear that `e^{-T}` in (i) is the inverse.
- **S5. The form** `β` is `L2 →ₗ[ℂ] L2 →ₗ[ℂ] ℂ` with `∃ C, ‖β x y‖ ≤ C‖x‖‖y‖`, which is "bounded bilinear". (ii) is
  `IsBalanced β T`; the continuity that is part of `def:balanced` (Definition 2.1) is the bound.
- **S6. The vocabulary of the first paper.** `IsHypercyclic`, `IsCyclic`, `IsWeaklyMixing`, `SatisfiesHC`,
  `IsStronglyHypercyclic`, `IsBalanced`, `L2` are the definitions of `Statement.lean` of the first project. "Weakly
  mixing" is topological transitivity of `T ⊕ T`; the Hypercyclicity Criterion is the form of Bès and Peris;
  `T ⊕ T` is `T.prodMap T` on `X × X`, whose topology is that of `X ⊕ X`.
- **S7. `θ`** is a real number with the hypotheses `0 < θ` and `θ ≤ 1`, as printed.
- **S8. The adjoint** is `ContinuousLinearMap.adjoint`, the Hilbert space adjoint.

What the paper says outside `thm:main` (Theorem 1.1) is not part of `MainTheorem`.

## Reused from the first project

| This paper | Declaration in the first project (namespace `InvSubset`) | Difference |
|---|---|---|
| `def:balanced` (Definition 2.1) | `IsBalanced`; `IsBalanced.iterate`, `IsBalanced.aeval` for powers and polynomials | the continuity of `β` is a separate hypothesis |
| `lem:balanced` (Lemma 2.2)(a) | `not_isCyclic_prodMap_of_balanced` | see below |
| Lemma 2.2(b) | `not_weaklyMixing_of_balanced`; with `weaklyMixing_of_HC`, `not_HC_of_balanced` for the Hypercyclicity Criterion | see below |
| Lemma 2.2(c) | none is needed: no later statement of the paper uses it. (The first project has it as `IsBalanced.symm`) | |
| `lem:hankel` (Lemma 2.3)(a) | `IsBalanced.apply_pow_pow_eq_symbol`, `IsBalanced.symbolOf_eq_zero`, `IsBalanced.symm_of_isBlock` | see below |
| Lemma 2.3(b) | `hankelForm`, `hankelForm_apply_pow`, `hankelForm_isBalanced`; `IsBalanced.eq_hankelForm` | see below |
| Lemma 2.3(c) | `symbolEval`, `IsBalanced.apply_aeval_aeval` | see below |
| `lem:limitform` (Lemma 2.4) | `exists_limitForm_approx_of_formNorm_le` | see below |
| `subsec:blocks` (Section 2.1) | `IsBlock`, `IsBlock.powBasis`, `IsBlock.kappa`, `IsBlock.opNorm_le_kappa_mul`, `l1` | `‖e‖ = 1` is not in `IsBlock`; it is a field of `FLevel` and `NTower` |

Some proofs here, mainly in `Tower/Embed.lean`, `Tower/Paths.lean` and `Tower/Finite.lean`, are adapted from proofs
of the first project, since the towers of the two papers have different axioms; `NOTICE` lists the files.

- **Lemma 2.2.** Lean has it for every topological vector space over `ℂ`, and for a form that is jointly
  continuous. The hypothesis "Hausdorff" is not used, neither in Lean nor in the paper's proof. "`T ⊕ T` is not
  hypercyclic", the second half of (a), is no statement of its own, since a hypercyclic vector is cyclic.
- **Lemma 2.3.** The symbol is a function `ψ : ℕ → ℂ`. In (b) any `ψ` is allowed, and it is cut off at `d`
  (`truncSymbol`), which is the paper's extension by `0`. The formula `β(t^i e, t^j e) = ψ_{i+j}` is proved for all
  `i, j ≥ 0`, not only for `i, j < d`. (c) is stated for a balanced form and its symbol, which covers the forms of
  (b).
- **Lemma 2.4.** (i) The numbers `ε_n` are summable, and `M ≥ 0` is any bound of the norms `‖β_n‖`, not their
  supremum. (ii) Density is `Dense (⋃ n, Set.range (ι n))`. (iii) Uniqueness is among the bounded forms, as in the
  paper. (iv) The hypothesis on the operators is `ι_n t_n ι_n* x → T x` for every `x`, as in the paper; the
  adjoints are not needed.

## TS-0: shared definitions and elementary facts

`Common.lean`, `Basic/{Estimates,Exp,FormNorm}.lean`, `Tower/Defs.lean`, `Tower/TowerTheorem.lean`,
`Step/SepStep.lean`, `Conv/ConvStep.lean`, `Conv/LogNilSpec.lean`.

- **D1. `NTests`, `eq:tests` (2.1); `Lconst`, `eq:Lt` (2.2).** The dimension `d` is an argument. "`deg p < d`" is
  `natDegree p < d`, so the zero polynomial is a test when `d ≥ 1`. The supremum is Mathlib's `sSup`, which would
  be `0` for an unbounded set; `bddAbove_l1_derivative_NTests` shows that the set is bounded for a block.
- **D2. Why `L(t)` is finite.** The paper uses that the set of tests is compact. Lean uses the constant `κ` of the
  block: the coefficients of a test `p` are the coordinates of `p(t)e` on the chain, so `|p|₁ ≤ κ‖e‖`
  (`l1_le_of_mem_NTests`). The compactness is proved as well (`isCompact_coeff_NTests`), for the set of the
  coefficient vectors, since Mathlib has no topology on `ℂ[X]`.
- **D3. `HoldsX`, `def:expconv` (Definition 5.1).** It speaks of operators; that `(E, S, v)` is a block is said
  where it is used. The maximum in (X2) is split into two fields. The sign is an integer `σ` with `σ = 1 ∨ σ = -1`.
- **D4. `NTower`, `def:normtower` (Definition 3.1).** (i) `(K₀, t₀, e₀) = (ℂ, 0, 1)` is encoded up to an isometry
  as `d₀ = 1`, `t₀ = 0`, `‖e₀‖ = 1`. (ii) `μ_{n+1}` is required to be positive only at the separation levels, and
  `σ_n`, `c_n`, `η_{n+1}` are restricted only at the conversion levels. (iii) The second sentence of (N4) is stated
  for partial sums. (iv) The maximum in (N6) is split. (v) `η_{n+1} → 0` through the conversion levels is written
  with `ε` and `N`, and says nothing if there are finitely many of them. (vi) `Re⟨g(t_{n+1})v, w⟩` is
  `(⟪w, g(t_{n+1}) v⟫_ℂ).re`. (vii) The spaces live in `Type`.
- **D5. `NTower.IsHat`, `eq:hat` (3.5).** `thm:normtower` (Theorem 3.2)(a) has (3.5) for every entire function.
  Lean has it for the polynomials and for `z ↦ e^{sz}`, `s ∈ ℂ`, the only ones that occur in the proof of Theorem
  1.1. `‖T^{d_n}‖ ≤ d_n τ̃_n` is not a field; it follows.
- **D6. What `sec:proof` (Section 6) uses of the sections before it** is stated in three propositions, and Section
  6 is proved from them (`mainTheorem_of_steps`). `TowerTheorem` (`Tower/TowerTheorem.lean`) has what Section 6
  uses of Theorem 3.2: the strong convergence, `‖T‖ ≤ ‖t_n‖ + τ̃_n` (from (a), with (3.5) for `h(z) = z`), (b),
  (d), (e), and the density of `⋃_n ι_nK_n`. `SepStepExists` (`Step/SepStep.lean`) is `one:cor:P` (Corollary 4.10);
  its structure `SepStep` states (b) and (c) of `one:prop:nrs` (Proposition 4.5) with the operators `W^±` of
  `lem:seplevel` (Lemma 4.6). `ConvStepExists` (`Conv/ConvStep.lean`) joins `one:prop:convform` (Proposition 5.9)
  with the last assertion of `lem:convlevel` (Lemma 5.7). All three are theorems: `towerTheorem`, `sepStepExists`
  and `convStepExists` in `Assembly.lean`. In the same way `LogNilSpec` (`Conv/LogNilSpec.lean`) states what
  `sec:conversion` (Section 5) uses of `lem:lognil` (Lemma 5.4), and is the theorem `logNilSpec` in
  `Conv/LogNil.lean`.
- **D7. The exponential.** In place of "`h(T)` is a limit of polynomials in `T`" Lean uses one lemma,
  `comp_exp_eq`: if `DA = BD`, then `De^A = e^B D`. For `JAJ*` this gives `e^{JAJ*} = Je^A J* + (I − JJ*)`
  (`exp_conjHom`).
- **D8. `lem:formnorm` (Lemma 2.5).** The maxima are replaced by upper bounds `R`, `C`, `M`, and `‖β‖² ≤ RC` is
  `‖β‖ ≤ √(RC)`. (b) asks for a bound on the diagonal only.

## TS-5R

`Conv/Roots.lean`, `Conv/Model.lean`, `Conv/ModelForm.lean`.

- **R1. `lem:roots` (Lemma 5.2), the branch of `log q`.** It is `log(q(ζ)/q(0)) + log q(0)` on a disc on which
  `|q(ζ)/q(0) − 1| ≤ 1/2`. "At least `m` distinct solutions" is a `Finset` with `m` elements.
- **R2. `lem:model` (Lemma 5.3), the form of the statement.** `S0 t φ ζ` is a definition for a fixed orthonormal
  basis `φ`, as in the last sentence of the lemma, and its properties are proved for every `t` whose matrix in `φ`
  is strictly upper triangular (`IsStrictUpper t φ`). `max_k |ζ_k|` is the norm of `ζ` in `Fin d → ℂ`.
- **R3. Lemma 5.3, the basis.** Its existence is proved for the operator of a block only, the one case that is
  used, by Gram-Schmidt on `t^{d−1}e, …, te, e` instead of the flag of the kernels of the powers of `t`.
- **R4. Lemma 5.3, `h(S_0) = 0`.** Only for `h(z) = e^{sz} − q(z)`, `s ∈ ℂ` (`exp_smul_S0`).
- **R5. `one:lem:modelform` (Lemma 5.8), the basis `S_0^i e`.** "These vectors are a basis for small `ζ`" is: the
  operator `P` with `P t^i e = S_0^i e`, `i < d`, is invertible near `ζ = 0`, since it is continuous in `ζ` and is
  `1` at `ζ = 0`. The form is `β̂(x, y) = H(P⁻¹x, P⁻¹y)` with `H(t^i e, t^j e) = ψ̂_{i+j}`.
- **R6. `‖e‖ = 1`** is not used in any of the three lemmas; it is not part of `IsBlock`.

## TS-5V

`Conv/VonNeumann.lean`, `Conv/LogNil.lean`. The constants are the paper's.

- **V1. `eq:vN` (5.2), polynomials only.** `norm_aeval_truncShift_le` bounds `‖p(U_N)‖` by any `M` with `|p| ≤ M`
  on the unit circle. The paper states (5.2) for functions analytic near the closed disc. That form is not needed:
  `lem:lognil` (Lemma 5.4) follows from the case of polynomials, applied to the Taylor polynomials of `ℓ_r` and to
  the partial sums of the exponential series, by uniform limits on the circle.
- **V2. (5.2), the route.** `ℂ^N` is embedded into `ℓ²(ℤ)` instead of `L²` of the circle; `p(U_N)` is the
  compression of `p(W)`, `W` the bilateral shift. `W` is unitary, so `p(W)` is normal, its norm is its spectral
  radius, and its spectrum lies in `p` of the circle.
- **V3. Lemma 5.4(b)** is proved for every complex `s`, from `s = 1` and `sN_ζ = N_{sζ}`.
- **V4. Lemma 5.4(c)** is proved with the Taylor polynomials `p` of `ℓ_r` in place of the series:
  `‖p(U_N)y − p(1)y‖ ≤ Σ_{k≥1} (r^k/k) k N^{-1/2} ≤ e^a N^{-1/2}`, and `p(1) → ℓ_r(1) = a`. Otherwise it is the
  paper's proof.
- **V5. `eq:box` (5.3)** is proved with the outer bounds `−log 2`, `a` and `π/2`. The inner ones, `−log(1+r)` and
  `arcsin r`, are used nowhere.

## TS-4F

`Step/Factors.lean`, `Step/Series.lean`.

- **F1. `lem:factors` (Lemma 4.2) is proved.** The paper cites this lemma and does not prove it. The proof in Lean
  is described at the head of `Step/Factors.lean`. It takes the zeros of a Taylor polynomial of `(1 − z²)^{−1/N}`,
  whose coefficients come from the differential equation `N(1 − u)A' = A` of formal power series; no fractional
  power occurs. `Step/Factors.lean` proves an auxiliary statement of our own, with pairs of conjugate numbers
  (`exists_factors`); the lemma as printed is derived from it (item A11).
- **F6. Theorem 4.9(c), the coefficients `φ_{j,i}`.** The bound is stated for a polynomial `P` with
  `P · ∏_k (1 − ω_k z) ≡ 1` modulo `z^d` and at most `r` factors; there is no inverse power series in the
  statement.

## TS-3A

`Tower/Embed.lean`, `Tower/Hat.lean`, `Tower/Limit.lean`: `subsec:limit` (Section 3.3) and `thm:normtower` (Theorem
3.2)(a), (c), (e).

- **L1. `eq:hat` (3.5)** is proved for polynomials and for `h(z) = e^{sz}`, `s ∈ ℂ` (see D5). The formula
  `h(t̂_n) = h(0)(I − Î_n) + (h(t_n))^` is proved for each of the two cases, and for any `*`-homomorphism in place
  of `X ↦ X̂` (`aeval_starHom`, `exp_starHom`); the rest of the argument is done once, for `c(I − Î_n) + Ŷ` with
  `Yu = cu` for some `u ≠ 0`.
- **L2. `*`-homomorphisms are contractions** (`subsec:tower` (Section 3.2)): from Mathlib,
  `NonUnitalStarAlgHom.norm_apply_le`.
- **L3. `eq:tw-iota` (3.4).** The isometries `ι_n` come from orthonormal bases of the `K_n` with
  `V_n b^n_j = b^{n+1}_j`, chosen recursively, not from a unitary on `K_{n+1} ⊖ V_nK_n`.
- **L4. The operator `X̂`** is the strong limit of `ι_mΦ_{m,n}(X)ι_m*` for `m ≥ n`, as in the paper; `X ↦ X̂` is
  one object, a `*`-homomorphism (`IsNEmbedding.hat`). That `Î_n` is a projection is used only in the estimate of
  the norm.
- **L5. Theorem 3.2(e).** For `z` in the spectrum of `T`, `z^{d_n}` is in the spectrum of `T^{d_n}`, so
  `|z| ≤ ‖T^{d_n}‖^{1/d_n} ≤ (d_nτ̃_n)^{1/d_n}`; the spectral radius does not occur by name. The levels are any
  function `φ : ℕ → ℕ`, not necessarily increasing.
- **L6. One estimate more:** `‖T‖ ≤ ‖t_n‖ + τ̃_n` for every `n` (`NTower.IsLimit.norm_le_add`); `subsec:mainproof`
  (Section 6.2) uses it for `n = 0`.

## TS-3B

`Tower/Paths.lean`, `Tower/Finite.lean`, `Tower/Cyclic.lean`, `Tower/Hypercyclic.lean`. The constants are the
paper's.

- **C1. `lem:paths` (Lemma 3.3), encoding.** `N = n_1 + k`, and `V_{N,n_1}` is defined by recursion on `k`
  (`NTower.Vpath`). The sequences of signs and their average are the types `Signs` and `avg` of the first paper's
  Lean, imported.
- **C2. `lem:finite` (Lemma 3.4), encoding.** `N = n_0 + 1 + k`, and `V_{N,n_0}` is written `V_{N,n_0+1}V_{n_0}`.
  The assertion of (N5) with `μ` in place of `μ_{n_0+1}` is the definition `NTower.Separates`.
- **C3. Lemma 3.4, the good sequences.** "At least half of the sequences are good" is not stated. For every `ω` one
  has `Re⟨p_ω(t_{n_0+1})v', w'⟩ ≥ μ(1 − 16‖v' − V_{n_0}a‖² − 16‖w' − V_{n_0}a'‖²)` with `v' = W_ωv`, `w' = W_ωw`,
  and the average of this inequality gives the same `μ/2`.
- **C4. `thm:normtower` (Theorem 3.2)(b), for `T*`.** Cyclicity for `T*` follows from that for `T`, since the
  orthogonal complement of a `T*`-invariant subspace is `T`-invariant (`isCyclic_adjoint` of the first paper); the
  paper uses its first step again for the pair `(y, x)`.
- **C5. Theorem 3.2(d), `eq:strong` (3.11).** The convergence `e^{σc_{n_j}T} → q(T)` is not stated. Lean proves
  what the proof takes from it: `q(T)x` and `q(T)*x` lie in the closures of the orbits of `x`, for every `x`
  (`mem_closure_orbit_of_approx` of the first paper).

## TS-4A

`Step/Joining.lean`, `Step/Def.lean`, `Step/Structure.lean`.

- **A1. `one:def:step` (Definition 4.3), the order.** `StepParams` holds the block and the parameters
  `τ, ϱ, D, m, ω_j`, without `ε`. Then come `x`, `y`, `one:lem:structure` (Lemma 4.4)(a), (b), (d), then `Γ` from
  the basis of (b), then `S ε = x + εΓ`, then (c). So `Γ` and `S` are defined in `Step/Structure.lean`. `S ε` is
  defined for every real `ε`; `0 < ε` and `ε‖Γ‖ ≤ τ` are hypotheses of the theorems that need them.
- **A2. Definition 4.3, the indices.** The field `ω` is a function on `ℕ`, of which only the values at `1, …, D-2`
  are used; `mult j` is the paper's `ω_j` for every slot `j`. Slots are numbered by natural numbers, and `v_j` and
  `[b]_j` are `0` if `j` is not a slot. So both formulas in `one:eq:w` (4.3) are one formula for all `j ≥ 0`.
- **A3. `one:eq:y` (4.2).** `y` is defined as the sum of the shift and of the diagonal part, as in the proof of
  Lemma 4.4(a); the two formulas of (4.2) are theorems (`slot_y_zero`, `slot_y_succ`).
- **A4. Definition 4.3, `V` and `P_±`.** `V` is a bounded operator here; that it is an isometry is Lemma 4.6, as in
  the paper. `P_±` is `ι_±ι_±*`; that it is an orthogonal projection is not stated, since only `P_± v = [v_j]_j` is
  used.
- **A5. `lem:joining` (Lemma 4.1)** is proved; the paper cites it and does not prove it. The first identity is
  proved for every `ε`, and for every `j ≥ 0` with `f_{ij} = 0` for `j ≥ D'`. The last sentence is: the vectors
  `S^k f_{00}`, `k < dD'`, span the space. `d, D' ≥ 1` is not a hypothesis.
- **A6. (4.3) and Lemma 4.4(b), `y^{D'} = 0`.** The product `∏_{k<j} (y - ω_kx)` is `F(x,y)` for the polynomial
  `F = ∏_{k<j} (u - ω_kz)` (`slotPoly j`, the paper's `π_j` in `one:lem:slots` (Lemma 4.7)), and the product for
  `j = D` is computed in `ℂ[z,u]`, by the homogenization of the polynomial in `one:eq:factors` (4.1)
  (`factor_identity`). Otherwise it is the paper's proof.
- **A7. Lemma 4.4(b), the basis.** Lean shows that the vectors `f_{ij}` span, by induction on the last slot in
  which a vector is not zero, and counts them; the paper shows that they are independent.
- **A9. Hypotheses.** `D ≥ 2d+2` is used only for `D ≥ 4` and for `d ≤ D` in `factor_identity`, and `‖e‖ = 1` only
  for `‖[e]_0‖ = 1`.
- **A10. Lemma 4.4(a), the last bound.** `‖y - x(P₊ - P₋)‖ ≤ τ` is a theorem of its own (`norm_y_sub_le_τ`), and
  the bound `2τ` of the statement (`norm_y_sub_le`) follows from it.
- **A11. `lem:factors` (Lemma 4.2)** as printed, with one number `ω_j` for every slot, is `exists_multipliers` in
  `Step/Def.lean`. It is derived from `exists_factors` in `Step/Factors.lean` (item F1): the numbers are those of
  that theorem together with their conjugates, so that even `|ω_j| ≤ τ_*/2`.

## TS-5N

`Conv/ExpNil.lean`, `Conv/Level.lean`: `prop:expnil` (Proposition 5.5) and `lem:convlevel` (Lemma 5.7).

- **E2. Proposition 5.5, `d ≥ 1`** is a hypothesis (`0 < L`). The paper takes it for granted; for `d = 0` its
  `max_k` is over the empty set, and `ρ_0` could be negative.
- **E3. Proposition 5.5, the hypotheses.** "Diagonalizable" is given by unit eigenvectors `w_k`. `δ ≤ 1` is not
  used; it stays, as in the paper. `lem:lognil` (Lemma 5.4) enters as the hypothesis `LogNilSpec`, which
  `logNilSpec` of `Conv/LogNil.lean` proves.
- **E5. `eq:3gamma0` (5.5)** holds with `2γ_0` (`norm_sub_cutOp_le` of the first project): the difference maps
  `ay + u`, `u ⊥ y`, to `a(N_ky − ζ_ky) + ⟨u, N_k*y − ζ̄_ky⟩y`, two terms of norm at most `γ_0‖x‖` each. Lean goes
  on with `3γ_0`, so the constants are the paper's.
- **E6. Proposition 5.5(iii).** The paper's claim that the form on `E_0 ⊕ G°` is `β̂ ⊕ β°` is one identity,
  `(β̂ ⊕ β°)(Z̃x, Z̃x') = β_Ñ(x, x')` for all `x, x'` (`sumForm_glueTo` of the first project), instead of a check
  of cases; the bound for `β_Ñ` itself is not needed, only that for `β°`.
- **E7. `lem:convlevel` (Lemma 5.7), the hypotheses.** Instead of a conversion step Lean has the two blocks, the
  isometry `J` and (X1); neither (X2), (X3) nor the target, the sign and `c` are used.
- **E8. Lemma 5.7, the normalization** `g = p/max{1, ‖p(S)‖}` is a lemma of its own (`exists_mem_NTests_of_near`).

## TS-6

`Construction/Level.lean`, `Construction/Next.lean`, `Construction/Tower.lean`, `Construction/Forms.lean`,
`Main/Consequences.lean`, `Main/Theorem.lean`. `thm:main` (Theorem 1.1) is proved from `SepStepExists`,
`ConvStepExists` and `TowerTheorem` (`mainTheorem_of_steps`); the proof is that of `subsec:mainproof` (Section
6.2), in its order.

- **C2. `eq:budget` (6.1), the state of the recursion.** The numbers of the levels `k ≤ n` are kept as one number,
  `M_n`, the smallest of `2^{−k}/L(t_k)`, `2^{−kd_k}/d_k` (`k ≤ n`) and `η_{k+1}/(c_k e^{2c_k})` (`k < n` odd).
  Then (6.1) reads `τ_{n+1} = 2^{−n−1} min{θ, M_n, μ̄_n/(28 L(t_n))}`, and `eq:tails` (6.2), `eq:tails2` (6.3) are
  one inequality, `τ̃_k ≤ min{θ, M_k}`.
- **C4. `lem:istower` (Lemma 6.1), (N2).** `d_n → ∞` comes from `d_{n+1} ≥ 2d_n` at the even levels, which is what
  `SepStep` has, and not from `d_{n+1} ≥ 4d_n`.
- **C5. Lemma 6.1, the levels.** `M_{n+1}` and `μ̄_{n+1}` are computed from `M_n` and `μ̄_n`. The pairs
  `(q_n, σ_n)` are chosen for every `n`, and those with an even index are not used.
- **C6. The Hypercyclicity Criterion** (Section 6.2). The paper cites Bès and Peris for "then `A ⊕ A` is
  hypercyclic". Lean uses that the criterion implies weak mixing (`InvSubset.weaklyMixing_of_HC`), which has a
  short direct proof, and that `e^T` and `e^{−T}` are not weakly mixing.
- **C7. "The consequences"** are a theorem of their own (`consequences`), for every `T` on `ℓ²` with spectrum `{0}`
  and (i) and every bounded `β ≠ 0` with (ii).
- **C8. `‖e^T − I‖ ≤ 2θ`**, which Section 6.2 also proves, is `norm_exp_sub_one_le_two_mul`. It is part neither of
  Theorem 1.1 nor of `MainTheorem`.

## TS-4B

`Basic/Chain.lean`, `Step/NRS.lean`, `Step/SepLevel.lean`.

- **N1. `subsec:blocks` (Section 2.1), the two facts on the chain.** Both are proved with polynomials: every vector
  is `g(t)e`, and `g(t)e ∈ ran t^k` if and only if `z^k` divides `g` (`k ≤ d`); the inverse of `g(t)` comes from
  `gcd(g, z^d) = 1`. The paper gets the first fact from the last `k` vectors of the chain. That the order of a
  vector is unique is part of the statement. `‖e‖ = 1` is not used.
- **N2. `one:prop:nrs` (Proposition 4.5)(b), the number `μ`.** Lean uses that the set of the pairs `(v,w)` is
  compact, and that the test of one pair gives at least half of its value for all pairs near it; `μ` is the
  smallest of finitely many numbers. The maximum over the tests is not used, so neither is the compactness of
  `𝒯(K^{D'},S)`.
- **N3. Proposition 4.5(b), the polynomial `p_0`.** The paper takes `p_0 ∈ z²ℂ[z]` of degree less than `dD'`
  "because `S^{dD'} = 0`". Lean writes this out: `p_0` is the remainder of `z²p` modulo `z^{dD'}`, and `z²` divides
  it, since `dD' ≥ 2`.
- **N4. Proposition 4.5(c), the sums.** With `p_± = z²q_±` the polynomial `g_0` is `q_-g_- + q_+g_+`, and the two
  sums over `i` are one lemma, used for each sign (`norm_aeval_mul_sub_le`). The case `d ≤ 2` is not separate,
  since then `q_± = 0`.
- **N5. Proposition 4.5(c), the normalization** is `g = g_0/max{1, ‖g_0(S)‖}` instead of `g_0/(1 + ½·7L(t)τ)`, with
  the lemma `exists_mem_NTests_of_near`, which `lem:convlevel` (Lemma 5.7) uses too. The bound `7L(t)τ` is the
  same.
- **N7. `lem:seplevel` (Lemma 4.6).** `V` as an isometry is `Viso`, and `Φ` is of the type of *-homomorphisms. The
  fields of `SepStep` without forms are `sepLevel_fields`; `sepStep` is the whole structure, for a form with the
  two estimates of `one:cor:P` (Corollary 4.10).

## TS-4C

`Step/Slots.lean`, `Step/NormalForm.lean`, `Step/Form.lean`, `Step/Exists.lean`. The constants are the paper's.

- **H1. `one:lem:slots` (Lemma 4.7), the congruences.** `φ_j ≡ ∏ (1 − ω_kz)^{-1}` is stated without power series:
  `z^d` divides `φ_j ∏_{k=j}^{D-2} (1 − ω_kz) − 1`. `one:eq:slots` (4.4) holds for every `j ≥ 0`, since `[a]_j = 0`
  if `j` is not a slot, and the second part of `one:eq:h` (4.5) for `j = 0` too.
- **H2. Lemma 4.7, "homogeneous of degree `j`"** is a statement on coefficients (`IsHomog`): the coefficient of
  `u^n` in `π_j` is `c z^{j-n}`, where `c` is the coefficient of `z^{j-n}` in `π_j(z,1)`. This is the form in which
  the proof of `one:thm:form` (Theorem 4.9)(a) uses it.
- **H3. Lemma 4.7, the formula for `π_{D-1}`** (`slotPoly_last_congr`) is proved, but no other Lean theorem uses
  it.
- **H4. `one:lem:normalform` (Lemma 4.8), the generality.** The forms are defined for every complex vector space
  with a basis `(f_{ij})`, and all parts are proved for every pair `x`, `y` as in `lem:joining` (Lemma 4.1); the
  step is a special case. `ε` is a complex number. The first half of (a) and the symmetry hold for every `ε`, and
  the converse for `ε ≠ 0`.
- **H5. Lemma 4.8(a), the proof.** Lean does not use `lem:hankel` (Lemma 2.3). That `β^ε_Ω` is balanced is checked
  at the basis, in four cases (`i = d-1` or not, `i' = d-1` or not); this needs no `ε ≠ 0`. The converse is
  `ε^{j+j'}β(f_{ij},f_{i'j'}) = β(f_{00}, S^{i+i'+d(j+j')}f_{00})` with Lemma 4.1, for
  `Ω(z^iu^j) = β(f_{00},f_{ij})`.
- **H6. Theorem 4.9(a)** is five theorems, one for each kind of pairs of slots. They come from one formula for all
  pairs (`stepForm_zero_bracket`).
- **H7. Theorem 4.9(c), the row sums.** As in the paper, `lem:formnorm` (Lemma 2.5)(a) is applied once, to the
  matrix of the bounds for all pairs of slots. The sums are bounded a little less sharply: by `1 + ϱ + 2ϱ/τ` for
  the slot `0` and by `ϱ + 2ϱ/τ` for a slot of the tail, where the paper has the factor `ϱ^{D-1}`. The result
  `1 + 4ϱ/τ` is the same.
- **H8. Theorem 4.9(d), hypotheses.** `ϱ ≤ 1 − ‖t‖` is used for (c) and for the bound for `‖β‖` only; `m ≥ D` is
  not used for the assertions that `β` is balanced and that `‖β − β^0‖ = ε‖γ_Ω‖`; `ε‖Γ‖ ≤ τ` is used nowhere.
- **H9. `one:cor:P` (Corollary 4.10).** The statement gives the step, with `τ` as prescribed and `m = D`, the
  number `ε`, and the form. That (a)–(c) of `one:prop:nrs` (Proposition 4.5) hold is a theorem on every step
  (`Step/NRS.lean`), and is not repeated.

## TS-5C

`Conv/Step.lean`, `Conv/StepForm.lean`: `thm:expconv` (Theorem 5.6) and `one:prop:convform` (Proposition 5.9).

- **G1. One theorem.** The proof of Proposition 5.9 goes through that of Theorem 5.6 step by step, so Lean proves
  Proposition 5.9 (`exists_expconv_form`) and gets Theorem 5.6 as the case `β_K = 0` (`exists_expconv`).
- **G3. Step 3, the block.** The dimension of `E` is the least `n` with `Q^n v = 0` (`exists_isBlock_cyclicSpan`),
  and it is at most `N` if `Q^N = 0`.
- **G4. `eq:restr` (5.15)** is used for `h(z) = e^{sz}` only, by the intertwining lemma (`exp_restrict_eq`,
  `adjoint_exp_restrict`), and as a statement of its own: (X1) to (X3) pass from `Q` on `H` to `S = Q|_E`
  (`HoldsX.restrict`).
- **G5. Steps 3 and 4 as a lemma** (`exists_holdsX_of_near`), from `eq:Qnear` (5.11), `eq:Qnorm` (5.13) and
  `eq:Qconv` (5.14) to the isometry and (X1) to (X3), for any invariant subspace that contains the vectors `Q^jv`.
  The constants are the paper's. The remark `κ ≥ 1` of `subsec:blocks` (Section 2.1) is proved from `‖t‖ ≤ 1` and
  `‖e‖ = 1` (`one_le_kappa`).
- **G6. `c_0 ≥ 1`** is not used; `c_0` is any natural number in `exists_expconv_form` and `exists_expconv`.
  `ConvStepExists` keeps the hypothesis, as in the paper.
- **G7. `lem:lognil` (Lemma 5.4)** enters as the hypothesis `LogNilSpec`, which `logNilSpec` of `Conv/LogNil.lean`
  proves.
