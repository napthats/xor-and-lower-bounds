# Multiplicative complexity of explicit single-output Boolean functions

**Research note · 15 December 2026.** Eight statements have been checked in Lean 4, including the general circuit lower bound. The explicit construction uses an external theorem. The mathematics, the Lean sources and the text were produced almost entirely by an AI model, and no human has checked the proofs ([details](#how-ai-was-used)). The work has not undergone peer review. Priority remains open.

Archived on Zenodo: [doi:10.5281/zenodo.25230847](https://doi.org/10.5281/zenodo.25230847) (all versions). Cite a specific version, such as [v0.1.1](https://doi.org/10.5281/zenodo.25230848), when referring to a particular statement.

We count binary AND gates in Boolean circuits with free XOR, constants and negation. The circuits have unrestricted depth and fan-out, and may reuse nonlinear intermediate values. The main claim concerns one output bit.

**Main result.** For one polynomial-time computable family and every sufficiently large $n$,

$$
\mathrm{MC}(f_n)\ge \tfrac32 n-O(\log n).
$$

This would answer the fixed-factor question in [Kojevnikov and Kulikov, Section 4](https://www.lirmm.fr/~ashen/nafit/2010-kulikov.pdf#page=7) and [Demenkov and Kulikov, Section 5](https://eccc.weizmann.ac.il/report/2011/026/download/#page=11). The lower bound grows linearly in the input length. It gives no superlinear lower bound for the total gate count.

## What to read and what was checked

| Claim | Evidence | Dependency |
|---|---|---|
| [Theorem 1](PROOF.md) · $n-d+\lceil n/2\rceil$ ANDs under property H | Mathematical proof and [Lean verification](LowerBounds/Cut.lean) | Elementary linear algebra and counting |
| [Corollary 2](PROOF.md) · explicit family with logarithmic loss | [Lean reduction](LowerBounds/Family.lean) from a statistical guarantee at all sufficiently large lengths | External construction of directional affine dispersers, cited in Section 2 of the proof |
| [Six-bit example](PROOF.md) · exactly four ANDs | Four-gate circuit, exhaustive Python test and [Lean proof of exact cost](LowerBounds/Six.lean) | Theorem 1 |
| [Proposition 3](DEGREE5.md) · at least 30 ANDs on 29 inputs, even after any change of terms below degree five | Mathematical proof, Python checks and [Lean proofs of the two combinatorial conditions](LowerBounds/Blocks.lean) | Theorem 1, elementary finite fields and the enumerations below |

**Proof idea.** Record both inputs to every AND after a cut. If two inputs to the circuit have identical records, restrict the prefix to an affine space that keeps both points. The difference between the two points is then a direction along which every suffix gate is invariant on that space. Property H rules this out. Counting the records forces the lower bound.

## Verification

Read the [verification guide](VERIFICATION.md) for the eight statements, their hypotheses and the [recorded axiom report](axioms.txt). The [circuit definitions](LowerBounds/Defs.lean) allow arbitrary depth and unrestricted reuse. The family theorem takes an explicit hypothesis on the distribution of two output bits. Lean checks the reduction to $3n/2-O(\log n)$ and to $4n/3$ for all sufficiently large lengths. The construction of a polynomial-time extractor and the algebraic part of the 29-bit argument remain outside Lean.

With Python 3.10+ and [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) on your path, run

```sh
python3 -I -B scripts/check.py
```

This runs the finite checks, builds the Lean library and audits the theorem signatures and axioms. Only Lean's bundled libraries are required.

### Run the Python checks separately

Python 3.10 or later, standard library only. Run this command in the repository root.

```sh
python3 -I -B verify.py
```

Compare with [expected.txt](expected.txt). The checker tests 3,906 hyperplane-direction pairs for the six-bit function. For the 29-bit function it checks the field modulus, all 128 subfamilies of index blocks and all 5,568 cyclic-window conditions. It does not enumerate circuits, search all 29-bit affine spaces, implement the external extractor or verify the general proof.

## Related work and scope

[Çalık, Sönmez Turan and Peralta, Section 4.3](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=924738#page=15) report six-input functions of multiplicative complexity six. Our [six-input example](PROOF.md) illustrates when Theorem 1 is tight. With $n=6$ and $d=5$, the theorem gives a lower bound of four ANDs, and an explicit circuit attains it.

The directional condition comes from prior work on [linear branching programs](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2022.4) and [affine non-malleable extractors](https://arxiv.org/abs/2404.17013). Both halves of the proof of Theorem 1 adapt known arguments. Restricting the prefix by affine equations is the substitution method behind the bound $n-d-1$ on the multiplicative complexity of affine dispersers noted by [Demenkov and Kulikov, Section 1](https://eccc.weizmann.ac.il/report/2011/026/download/#page=3). The collision argument for the suffix follows [Golovnev and Gurumukhani, Lemma 7.1](https://arxiv.org/pdf/2609.22732#page=23), which proves a lower bound for oblivious degree-2 decision trees. The contribution proposed here is the combination of the two arguments in circuits whose gate inputs may reuse nonlinear values, the count of both inputs of every AND after the cut, and the applications. We welcome checks of the circuit model, the quantifiers in H, the use of the external construction and the finite-field argument.

## How AI was used

- **Model.** The mathematics, the proofs, the Lean formalization, the Python checks and the text of these notes were produced almost entirely by the AI model `gpt-6.3-astra persistent`.
- **Human role.** The author, napthats, checked the related literature for omissions and decided what to publish. The author did not check the proofs, the definitions in [Defs.lean](LowerBounds/Defs.lean) or whether the Lean statements match the claims in the notes.
- **Other assistance.** Before publication, Claude Opus 5.5 in Claude Code assisted the literature check. It added the citations of Demenkov and Kulikov and of Golovnev and Gurumukhani, corrected one link and set up the repository and licenses. It also read the notes and the Lean sources without finding an error. This was not an independent review, and it changed no proof or Lean source.
- **What the checks cover.** Lean's kernel checks the eight proofs relative to the definitions in [Defs.lean](LowerBounds/Defs.lean). A mistake in those definitions, or in the correspondence with the ordinary circuit model described in [VERIFICATION.md](VERIFICATION.md), would not be caught. Readers should start with these two files. The external theorem and the algebraic part of the 29-bit argument are not machine-checked.

## Corrections and attribution

Please identify the revision and theorem when reporting a correction. The cited constructions and existing lower bounds belong to their respective authors.

## License

Copyright 2026 napthats.

- **Code** — the Lean sources, the Python scripts and the build and workflow configuration — is licensed under the [Apache License 2.0](LICENSE).
- **Notes** — the Markdown documents and the recorded outputs [expected.txt](expected.txt) and [axioms.txt](axioms.txt) — are licensed under [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0).

Works cited and linked here remain under their own terms.
