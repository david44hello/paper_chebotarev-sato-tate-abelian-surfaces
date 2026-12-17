# Chebotarev-Sato-Tate Laws Hold for All 33 Nongeneric Abelian Surface Groups in Number Field Towers

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Chebotarev-Sato-Tate Laws Hold for All 33 Nongeneric Abelian Surface Groups in Number Field Towers* (Part I).

This repository accompanies a series of four papers. The Lean proofs concern Theorem B of Part I (this paper) and Theorems F and G and Section 11.6 of Part IV. Section numbers are the same throughout the series; the line numbers in `lean/CLAIM_MAP.tsv` refer to the original combined manuscript.

## Summary

We prove Chebotarev–Sato–Tate equidistribution for all `33` nongeneric Sato–Tate groups of abelian surfaces over `ℚ` across towers of number fields. Given a totally real or CM Galois extension `R/ℚ`, a metabelian Galois extension `K/ℚ`, and a cyclic tower `Y` over any subfield of `R`, the joint distribution holds on every intermediate field `Y ⊆ M ⊆ YRK` in every conjugacy class of `Gal(YRK/M)` with actual joint component weights, with no modularity or disjointness assumption. For an elliptic curve `A` without geometric CM over a quadratic extension `D/F` of totally real or CM fields with geometrically nonisogenous non-CM conjugates, the two split traces of `Res_{D/F} A` are independent semicircles and the inert trace (counted through its upper norm) follows an inert upper-norm semicircle law; for geometrically isogenous conjugates, the inert trace is distributed as `η(x² − 2)` on each cell of the isogeny sign `η = ±1`, with `x` semicircular.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/chebotarev_sato_tate_abelian_surfaces_part1_v1.pdf` | Frozen `v1` manuscript PDF (Part I, 39 pages) |
| `paper/chebotarev_sato_tate_abelian_surfaces_part1.tex` | Public LaTeX source for Part I `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`17` mapped declarations across `12` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`17` mapped declarations across `17` mapped rows of `29` total rows: `7` unconditional + `10` conditional, `0` custom axioms, `0` cited axioms; arithmetic theorems including Theorem A and Theorems C, D, E, H, I remain in paper):** The arithmetic theorems, including Theorem A, remain outside Lean. Given the stated character means, moment identities, and Weil bounds, the following deductions are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, checked with `lake comparator` using `nanoda 0.4.32`) from Lean's three standard axioms: the semicircle laws of Theorem B and the fact that the isogenous inert law has second moment `2` (Part I), together with the identity covariance and trace-sign lower-density bounds `1/32` and `(6 − √6)/80` of Theorem F, the moments of Theorem G through weight eight (including `588`), and — given integer limits agreeing within each exceptional pair — the vanishing of those integer orders in Section 11.6 for the trivial line (Part IV). See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
