# projection-constant-bootstrap

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24732019.svg)](https://doi.org/10.5281/zenodo.24732019)

A quadratic inequality between the absolute projection constant of a finite-dimensional real normed space and its
Banach–Mazur distance to ℓ∞ⁿ, with a Lean 4 proof and a short paper.

- Paper: [paper/main.pdf](paper/main.pdf) (source: [paper/main.tex](paper/main.tex))
- Lean 4 proof: [ProjectionConstantLinear.lean](ProjectionConstantLinear.lean)

## The result

Let `V` be a nonzero subspace of ℓ∞ᴺ of dimension `n`, with projection constant `λ = λ(V)` and Banach–Mazur
distance `D = d(V, ℓ∞ⁿ)`. If `D < 2` and `Dλ < 2`, then

```
D (2 − Dλ) ≤ λ (2 − D),      that is,      λD² − (2 + λ)D + 2λ ≥ 0.
```

For `λ < (2 + 4√2)/7 ≈ 1.0938` the quadratic has two real roots `D₋(λ) < D₊(λ)`, with `D₊(λ) > √2`, and the
inequality says that `D` is not strictly between them. So a space that is already known to be within distance `√2`
of ℓ∞ⁿ satisfies

```
D ≤ D₋(λ) = 1 + 2ε + 6ε² + O(ε³),      ε = λ − 1,
```

and in particular `D ≤ λ/(4 − 3λ)`, `D ≤ 1 + 3ε` (for `ε ≤ 1/13`) and `D ≤ 1 + 2ε + 9ε²` (for `ε ≤ 1/20`).

## What this does and does not show

| Claim | Status |
|---|---|
| The inequality, for subspaces of ℓ∞ᴺ | Proved, checked by the Lean kernel |
| `D ≤ D₋(λ)` whenever `λ < 1.0938` and `D < D₊(λ)` (for instance `D ≤ √2`) | Proved, checked by the Lean kernel |
| `D ≤ 1 + 2ε + 9ε²` for `ε ≤ 160⁻⁸`, in every dimension | Follows from the above and the published Zippin–Bernau estimate. Lean takes that estimate as a hypothesis |
| `D ≤ 1 + 2ε + 9ε²` for `nε ≤ 35⁻³` | Follows from the above and Kobos's theorem (arXiv:2611.19902). Lean takes that theorem as a hypothesis |
| The inequality for every finite-dimensional real normed space | Follows by a standard approximation argument given in the paper. Not formalized |
| The conjecture of Deręgowska and Lewandowska (arXiv:2610.06141): `D ≤ λ/(4 − 3λ)` for all `λ < 4/3` | **Not proved.** Only the case `λ < 1.0938` with the extra assumption `D < D₊(λ)` |
| Complex spaces | Not covered |

Novelty has not been confirmed by a specialist. The paper says what was searched. If you know an earlier source for
the inequality or for a linear bound, please open an issue.

## How it was checked

- The Lean file compiles with Lean `v4.33.1` and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`:
  no errors, no warnings, no `sorry`, and `#print axioms` on the main theorems reports only `propext`,
  `Classical.choice` and `Quot.sound`.
- The two definitions at the top of the Lean file (`projectionConstant`, `distanceToSupSpace`) are copied unchanged
  from the formal statement of the conjecture on [Left to Solve](https://lefttosolve.com/p/arxiv-2610.06141)
  (`statements/arxiv-2610.06141.lean` in `lefttosolve2/open-math-agents`). The proofs were also compiled behind the
  verbatim upstream statement file.
- Negative controls: a slightly stronger inequality, and the bound `D ≤ λ/(4 − 3λ)` with the assumption `D ≤ √2`
  relaxed to `D ≤ 3`, both fail to compile with the same proofs.
- A numerical test on 54 hyperplanes of ℓ∞ᴺ (`N = 3, 4, 5`), with `λ` from the Blatter–Cheney formula and `D`
  minimised numerically, found no example in the excluded interval. This is a sanity check, not evidence of
  sharpness: those examples have `D ≈ 1 + ε`.

To re-check: install [elan](https://github.com/leanprover/elan), then in this directory

```
lake exe cache get
lake build
```

The check reported above was run by calling `lean` directly on the file against a Mathlib build at the commit
named above; the `lakefile.toml` here pins the same commit.

## How to cite

Use the "Cite this repository" button, or:

```bibtex
@misc{patil2026projection,
  author       = {Patil, D. and {Gemini} and {Claude}},
  title        = {A quadratic inequality between the projection constant and the {B}anach--{M}azur distance to $\ell_\infty^n$},
  year         = {2026},
  howpublished = {Preprint and Lean 4 formalization},
  doi          = {10.5281/zenodo.24732019},
  url          = {https://doi.org/10.5281/zenodo.24732019}
}
```

DOI for all versions: [10.5281/zenodo.24732019](https://doi.org/10.5281/zenodo.24732019). DOI for release v1.0.0:
[10.5281/zenodo.24732020](https://doi.org/10.5281/zenodo.24732020). The same release with the paper as a separate
PDF file on Zenodo: [10.5281/zenodo.24736732](https://doi.org/10.5281/zenodo.24736732).

## Authors and how the result was produced

Authors: D. Patil, Gemini (AI system, Google), Claude (AI system, Anthropic).

The inequality, its proof and the Lean formalization were produced by Gemini, run through the Antigravity agent and
operated by D. Patil. Claude independently re-checked the Lean file, ran the controls listed above, compared the
statements with the cited papers, and wrote the paper from the Lean proof. D. Patil posed the task, operated both
systems and directed the work.

The two AI systems are listed as authors because the mathematics and the text are theirs, and D. Patil does not wish
to claim credit for them. An AI system cannot take responsibility for a paper: D. Patil is responsible for the
contents of this repository and is the person to contact. No human mathematician has refereed the argument beyond
the machine check.

## Licence

- `ProjectionConstantLinear.lean`: Apache License 2.0 ([LICENSE](LICENSE)). Its first two definitions come from the
  Left to Solve repository, which is under the same licence; see [NOTICE](NOTICE).
- The paper and this README: Creative Commons Attribution 4.0 International (CC BY 4.0).
