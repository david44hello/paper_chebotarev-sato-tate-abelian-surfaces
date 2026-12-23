# Chebotarev-Sato-Tate Laws Hold for All 33 Nongeneric Abelian Surface Groups in Number Field Towers

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/JAQWS.ESFKK  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25567639  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25327275  
**Hexagon:** https://hexagonmath.org/2612.03683  

## Summary

We prove Chebotarev–Sato–Tate equidistribution for all `33` nongeneric Sato–Tate groups of abelian surfaces over `ℚ` across towers of number fields. Given a totally real or CM Galois extension `R/ℚ`, a metabelian Galois extension `K/ℚ`, and a cyclic tower `Y` over any subfield of `R`, the joint distribution holds on every intermediate field `Y ⊆ M ⊆ YRK` in every conjugacy class of `Gal(YRK/M)` with actual joint component weights, with no modularity or disjointness assumption. For an elliptic curve `A` without geometric CM over a quadratic extension `D/F` of totally real or CM fields with geometrically nonisogenous non-CM conjugates, the two split traces of `Res_{D/F} A` are independent semicircles and the inert trace (counted through its upper norm) follows an inert upper-norm semicircle law; for geometrically isogenous conjugates, the inert trace is distributed as `η(x² − 2)` on each cell of the isogeny sign `η = ±1`, with `x` semicircular.

## Repository Contents

- `paper/chebotarev_sato_tate_abelian_surfaces_v2.pdf` — Frozen `v2` manuscript PDF (39 pages).
- `paper/chebotarev_sato_tate_abelian_surfaces_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_chebotarev-sato-tate-abelian-surfaces/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_chebotarev-sato-tate-abelian-surfaces/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_chebotarev-sato-tate-abelian-surfaces/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 7 of 17 checked statements are proved unconditionally (semicircle probability mass and Catalan moments in Theorem B, the isogenous inert second moment in Theorem B, trace-support and root bounds in Section 10.4, dihedral generation of order eight in Section 10.4, and the explicit eighth and fourth moment values in Theorem G), and 10 (the split and inert semicircle laws of Theorem B, identity and joint covariance of Theorem F, general and explicit sign-density bounds of Section 10.2 and Theorem F, split and exchanging degree-eight moment averages of Theorem G, and untwisted integral-order saturation in Section 11.6) are proved from the Weil and Hasse bounds cited from Fite, Kedlaya, Rotger, and Sutherland, 2012 together with unformalized automorphic L-function, prime-mean vanishing, and germ pole-order results established in Sections 2–4, 10.2, and 11.2–11.6 of this paper, additionally assuming eventually nonempty samples for the split and inert laws of Theorem B and the split and exchanging moment averages of Theorem G and eventually positive linear averages with the specified lower-mode and paired integer limits for saturation, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A, C, D, E, H, and I, prime-counting and Chebotarev steps of Theorem B, automorphic L-functions and potential modularity of Section 10 and Theorem F, E7/E8 constant terms, twisted endoscopy, and twisted saturation of Theorem G, and the unconditional arithmetic statements of Theorems A–I are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 13:50:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
