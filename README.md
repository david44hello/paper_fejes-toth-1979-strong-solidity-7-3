# L. Fejes Tóth's strong-solidity conjecture (1979) holds for {7,3}

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/GDAEJ.SRWNL  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25551188  
**Hexagon Math:** https://hexagonmath.org/2611.01144  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24569387  
**Expanded Version (`v2`):** https://doi.org/10.5281/zenodo.25570568 (all versions: https://doi.org/10.5281/zenodo.24569389) · Hexagon: https://hexagonmath.org/2611.01143 · Permanent record: https://mathpreprints.org/GKHNL.ZKSMW  
**Cryptographic Timestamps:** https://github.com/david44hello/paper_fejes-toth-1979-strong-solidity-7-3/tree/main/timestamps

## Summary

A packing of open circular discs in the sphere, Euclidean plane, or hyperbolic plane is solid if no finite subset can be rearranged so as to form, together with the rest, a packing not congruent to the original one; it is strongly solid if it remains solid after any one circle is removed. L. Fejes Tóth conjectured that the face-incircles of the regular trihedral tiling {p,3} form a strongly solid packing for every p >= 6. A. Bezdek (1979) proved the conjecture for all p >= 8, leaving p = 6 (Euclidean) and p = 7 (hyperbolic) open. We prove that the face-incircles of {7,3} form a strongly solid packing, leaving the Euclidean hexagonal packing {6,3} as the sole remaining open case. Combining this with an exact evaluation of the grade of saturatedness g_7 = 3, we obtain the order of solidity k_7 = 1 = g_7 - 2, settling L. Fejes Tóth's (1980) order-of-solidity formula at p = 7.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_fejes-toth-1979-strong-solidity-7-3/tree/v1.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-11-29-000005` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000005&version=1 registers 5 selected statements, covering Theorem 1.1, Corollary 1.2, the tiling certification, and the two equivalences for packing and overlap of open discs, on tag https://github.com/david44hello/paper_fejes-toth-1979-strong-solidity-7-3/tree/v1.01/lean ). All 43 checked statements (Part I results comprising Theorem 1.1, Corollary 1.2, Lemmas 2.1–2.5, Proposition 3.1, Lemmas 3.2–3.3, 4.1, 4.3–4.5, and 5.1, Remark 4.2, and the in-text hyperbolic constants, metric-gap comparisons, and induction steps of Part I) are proved unconditionally using only Lean's three standard axioms. All results of Part II (the Euclidean hexagonal structural results, 30-circle counterexample, and near-lattice rigidity theorems for p = 6) and the unrestricted open Euclidean case p = 6 are not formalized as stated.

## Contents

- `paper/Goel_Fejes_Toth_1979_strong_solidity_7_3_v3.pdf` — Focused preprint (v3, 16 pages; mathematics unchanged from v1.00).
- `paper/tex/` — Complete LaTeX source (`Goel_Fejes_Toth_1979_strong_solidity_7_3_v3.tex` and `figures/`).
- `paper/Goel_Fejes_Toth_1979_strong_solidity_7_3_expanded_v2.pdf` — Expanded preprint (v2, 25 pages).
- `paper/tex_expanded/` — Complete LaTeX source for the expanded preprint (`Goel_Fejes_Toth_1979_strong_solidity_7_3_expanded_v2.tex` and `figures/`).
- `lean/` — Unconditional Lean 4 formalization (unchanged from tag `v1.01`; tag `v1.00` holds the 43-statement standalone comparison snapshot). See `lean/README.md` for details and verification instructions.
- `comparator/` — Independent Lean challenge statements and comparator configuration checking `lean/` (unchanged from tag `v1.01`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization and comparator code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (42 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 20:32:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980979** (`2026-12-20 20:49:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:09:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)
- **`expanded-v2`** — [`timestamps/expanded-v2/TIMESTAMP_PROOF.md`](timestamps/expanded-v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v2/SHA256SUMS.txt`](timestamps/expanded-v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:08:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981319** (`2026-12-23 15:19:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
