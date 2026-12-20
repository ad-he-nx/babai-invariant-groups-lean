# A characterization of Babai invariant groups

Adam Henriksson

Let $G$ be a finite group and let $S$ be an inverse-closed subset of $G$ omitting the identity. For each positive integer $d$, put

$$
M_d(S)=\left\{\sum_{s\in S}\chi(s)\ \middle|\ \chi\in\operatorname{Irr}(G),\ \chi(1)=d\right\}.
$$

Repeated values count once. The set $S$ may be empty and need not generate $G$. The group is **Babai invariant** if every isomorphism between undirected Cayley graphs on $G$ preserves these sets in every degree. The isomorphism may be any bijection of vertices preserving adjacency in both directions.

[Theorem 7.1](https://zenodo.org/records/25377265) characterizes this property by a finite coefficient test. The [statements](BabaiChallenge.lean) and [proofs](BabaiSolution.lean) cover five equivalent formulations and consequences for arbitrary finite groups.

## The criterion

Write $n=|G|$. Let $L$ be a core-free subgroup of index $n$ in a group $H$ of order at most $n!$. Choose embeddings $r,s:G\hookrightarrow H$ such that

$$
H=r(G)L=s(G)L,\qquad r(G)\cap L=s(G)\cap L=\{1\}.
$$

For each distinct set $t=LxL\cup Lx^{-1}L$ and each nonprincipal irreducible character $\chi$ of degree $d$, form

$$
u_r(\chi)_t=\sum_{\substack{g\ne1\\r(g)\in t}}\chi(g).
$$

Define $u_s$ in the same way. Take commuting variables $e_t$ with $e_t^2=1$. The test requires every coefficient of

$$
\prod_{\psi}\left(\sum_t (u_r(\chi)_t-u_s(\psi)_t)e_t\right)
$$

to vanish. Here $\psi$ runs over the nonprincipal irreducible characters of degree $d$. Test every ordered pair of embeddings, including the reverse order. For $b$ factors, only supports of size at most $b$ and of the same parity as $b$ can occur.

A choice of signs for the variables selects a union of orbits on unordered pairs in $H/L$. Both embeddings give Cayley descriptions of this graph. At these signs the linear expression for a single row is twice its character sum plus $d$. The product therefore detects whether a matching sum exists on the second side. Walsh inversion turns agreement at all sign choices into the coefficient identities.

## Formal results

All five declarations are in the namespace `BabaiPalomar`.

| Declaration | Statement |
| --- | --- |
| `exact_factorizations` | Babai invariance is equivalent to the test for simultaneous exact factorizations above. |
| `orbital_criterion` | Equivalently, test pairs of regular permutation subgroups satisfying the generation and nonconjugacy conditions of §7, using distinct orbital profiles. |
| `normalized_criterion` | The first labelling can be fixed and the second restricted to permutations fixing the identity. |
| `nonzero_coefficient` | Failure is equivalent to a single nonzero coefficient at a normalized permutation, degree, profile and relevant support. |
| `defect_zero` | Babai invariance is equivalent to vanishing of the sum of squared coefficient norms. |

The abstract test keeps all ordered complements and all nonprincipal characters, as in the formal verification note in v2. The bin $L$ contributes zero. Repeating a linear factor preserves vanishing at every sign assignment. In the permutation test, equal row profiles count once.

The comparison covers the coefficient criterion of §7. The structural results on solvability and special families, the isomorphism-weighted integer in §6, the variants in §§8–9 and the numerical certificates are outside its scope.

## Development

- [v1 · 15 December 2026](https://zenodo.org/records/25252058) gives the extension and group-equation approach and the exact factorization criterion.
- [v2 · 18 December 2026](https://zenodo.org/records/25377265) presents the revised paper, the Lean proof of the criterion and separate programs and certificates for the finite calculations.

The question originates in [Babai’s work on Cayley spectra](https://doi.org/10.1016/0095-8956(79)90079-0). Abdollahi and Zallaghi gave [counterexamples to universal invariance](https://doi.org/10.1080/00927872.2014.967398) and formulated the [BI-group problem](https://arxiv.org/abs/1710.04446v1).

## Verification

The port uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). With Elan, Git and Python 3.11 or later installed, run the following commands from the repository root.

```sh
python3 scripts/check-lean-sources.py
python3 scripts/check-project.py
lake exe cache get
lake build BabaiChallenge BabaiSolution
python3 scripts/check-axioms.py
```

The five proof placeholders in [BabaiChallenge.lean](BabaiChallenge.lean) mark the statements for Comparator. This file imports only Mathlib. [BabaiSolution.lean](BabaiSolution.lean) imports the proof library independently. The [axiom audit](Audit.lean) checks the proved declarations against `propext`, `Classical.choice` and `Quot.sound`.

On Linux with Bubblewrap available, run `bash scripts/verify-comparator.sh` for a local comparison. The [GitHub workflow](.github/workflows/preflight.yml) calls Palomar’s full preflight for the exact commit. [Comparator configuration](comparator.json) · [Formalization metadata](formalization.yaml).

## Reading the proof

- [Statement](Babai/Statement.lean) relates the trace-sum definition to graph isomorphisms. [Principal](Babai/Principal.lean) uses complements to recover a missing degree-one value hidden by the valency.
- [Regular](Babai/Regular.lean), [Orbit](Babai/Orbit.lean) and [Reduction](Babai/Reduction.lean) pass from two labellings to a minimal join of regular subgroups and its orbits on unordered pairs.
- [Walsh](Babai/Walsh.lean), [Coefficients](Babai/Coefficients.lean) and [Criterion](Babai/Criterion.lean) give sign inversion, the coefficient recurrence and the orbital criterion.
- [Normalized](Babai/Normalized.lean) proves the one-permutation reduction and witness theorem. [Scalar](Babai/Scalar.lean) gives the norm test.
- [Factors](Babai/Factors.lean), [DoubleCosets](Babai/DoubleCosets.lean) and [Intrinsic](Babai/Intrinsic.lean) identify the point stabilizer and prove the abstract criterion in both directions.

## Attribution and licence

The preprint credits GPT-6.3 Astra with the main AI contributions to the proof. OpenAI Codex (GPT-6) assisted with the port, the comparison files, testing and submission materials.

[Source notes and changes](THIRD_PARTY.md) · [File inventory](provenance/sources.tsv) · [CC BY 4.0](LICENSE).
