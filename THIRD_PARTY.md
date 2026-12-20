# Sources and attribution

Adam Henriksson · A characterization of Babai invariant groups

## Mathematical sources

[The first preprint](https://zenodo.org/records/25252058) appeared on 15 December 2026. [The revised preprint](https://zenodo.org/records/25377265) appeared on 18 December 2026 and includes the formal proof. The central result here is the equivalence in Theorem 7.1. The source paper credits Babai, Abdollahi and Zallaghi for the original question and the undirected formulation. The [metadata](formalization.yaml) identifies the papers and the precise statement corresponding to each declaration.

## Lean source

The original library is in [Babai.zip](https://zenodo.org/records/25377265/files/Babai.zip?download=1), under `Lean/`. The SHA-256 digest of the archive is `87a9598dc9126344a8e181663a80976cd1d4534caa80352748685bde35ca7aa4`. The v2 deposit and this port use [CC BY 4.0](LICENSE). Attribution also applies to the chapter and file references in the documentation.

[The inventory](provenance/sources.tsv) records the source and ported SHA-256 digests of all 17 library modules. Each path is relative to the archived `Lean/` directory and the repository root respectively.

- `module` records the change to Lean’s module system, with public imports and exposed definitions.
- `module-api` also records updates to Lean and Mathlib interfaces or proof syntax. These include symmetry and irreflexivity fields for simple graphs, the categorical action morphism, finite minimization, visibility of the simplicity proof for the trivial representation, updated lemma names and simplifier arguments. Explicit elimination and rewriting in [Characters](Babai/Characters.lean) avoid generated private names in comparison declarations.

The archive uses Lean 4.19.0. The submission uses Lean 4.35.0 with the corresponding Mathlib revision and its pinned dependencies. The five propositions have the same mathematical hypotheses and conclusions as the v2 library. The standalone challenge restates the necessary definitions, including the finite character index. The solution uses the library proofs directly.

The original `Check.lean`, `Replay.lean` and shell runner belong to the archived build. This repository supplies [the five-theorem audit](Audit.lean), Comparator configuration and a Palomar workflow for the port. The Python calculations and JSON certificates from the preprint are separate from the formal proof.

## Submission tools

The source scanner and local comparison runner come from [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6), under the [Apache License 2.0](licenses/Apache-PalomarTemplate.txt). The GitHub workflow invokes [PalomarSubmission at the pinned revision](https://github.com/PalomarRegistry/PalomarSubmission/tree/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92). Mathlib and the other Lake dependencies retain their respective licences.

The preprint records AI assistance with the research, programs and draft, with the main AI contributions to the proof from GPT-6.3 Astra. OpenAI Codex (GPT-6) assisted with the port, comparison interface, validation and documentation.
