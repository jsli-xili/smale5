# Binary Diophantine Equations and Smale's Fifth Problem

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24992662.svg)](https://doi.org/10.5281/zenodo.24992662)

Jiashuo Li · Paper and machine-level formalization in Lean 4

[Paper (PDF)](paper/smale5.pdf) · [LaTeX source](paper/smale5.tex)

We prove that deciding whether a densely encoded polynomial $f\in\mathbb Z[X,Y]$ has an integer zero is in NP. This resolves [Smale's fifth problem](Smale5/MainTheorems.lean#L58-L64) and its [stronger NP formulation](Smale5/MainTheorems.lean#L68-L78).

## Main results

| Paper | Result | Lean theorem |
| --- | --- | --- |
| [Theorem 1](paper/smale5.tex#L45-L47) | Deciding whether the integer zero set is infinite is in NP. Finiteness is in coNP. | [`theorem1`](Smale5/MainTheorems.lean#L28-L31) |
| [Theorem 2](paper/smale5.tex#L48-L50) | Integer feasibility for absolutely irreducible nonhyperbolic curves is in promise-NP. | [`theorem2`](Smale5/MainTheorems.lean#L34-L35) |
| [Corollary 3](paper/smale5.tex#L51-L53) | Integer feasibility is in NP and decidable in deterministic time $2^{s(f)^{O(1)}}$ for [dense input length](Smale5/MainTheorems.lean#L46-L54) $s(f)$. | [`corollary3`](Smale5/MainTheorems.lean#L38-L39) |
| [Lemma 4](paper/smale5.tex#L58-L64) | An absolutely irreducible genus-zero curve with one or two points at infinity and a nonsingular rational point admits a [polynomial-size birational parametrization](Smale5/Paper/Lemma4.lean#L31-L68). | [`lemma4`](Smale5/MainTheorems.lean#L42-L43) |

## Lean formalization

All four numbered results are formalized in Lean 4, including unconditional machine-level proofs of Smale’s fifth problem and its stronger NP formulation.

```lean
import Smale5

#check Smale5.main
#print axioms Smale5.main
```

[Main theorems](Smale5/MainTheorems.lean) · [Specifications](Verification/Specifications.lean#L21-L71) · [Dense encoding](Smale5/DenseEncoding.lean#L161-L176) · [Machine model and complexity classes](Smale5/Definitions.lean#L174-L226) · [Axiom audit](CoreAudit.lean)

## Build and verify

Install [Elan](https://github.com/leanprover/elan) and run `lake build`. For a cached build with specification checks, kernel replay and an axiom audit, use Python 3.10 or later.

```sh
python3 Verification/verify.py --fresh --mathlib-cache
```

## License

The Lean code is licensed under [Apache 2.0](LICENSE). The author retains copyright in the paper. The PDF is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Acknowledgments

Levent Alpöge, his anonymous collaborator and Claude formalized the quantitative Siegel theorem. We use [Andrew V. Sutherland's edition](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta) with the original [license](Vendor/Alpoge/LICENSE) and [notices](Vendor/Alpoge/NOTICE).

The machine model reuses code from Li's [matching-mimicking-networks](https://github.com/jsli-xili/matching-mimicking-networks/tree/d6d7514911dbf94a8eeeba724b34e750668fd8b4/MMN). ChatGPT assisted with developing and checking the Lean proofs.
