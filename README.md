# L. Fejes Tóth's strong-solidity conjecture (1979) holds for {7,3}

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Current Version (Focused Preprint):** v2 (December 20, 2026; Lean wording standardized, mathematics and cited v1.00 proof link unchanged)  
**First Version:** November 25, 2026 (first public Zenodo release: v1.00, November 26, 2026, 20:55 UTC)  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.24569387](https://doi.org/10.5281/zenodo.24569387)  
**Preprint (Zenodo, v2):** [https://doi.org/10.5281/zenodo.25462170](https://doi.org/10.5281/zenodo.25462170)  
**Preprint (Zenodo, v1.00):** [https://doi.org/10.5281/zenodo.24569388](https://doi.org/10.5281/zenodo.24569388)  
**Expanded Version (with further results):** [https://doi.org/10.5281/zenodo.24569389](https://doi.org/10.5281/zenodo.24569389)  
**Lean 4 Formalization (tag `v1.00`):** [https://github.com/david44hello/paper_fejes-toth-1979-strong-solidity-7-3/tree/v1.00/lean](https://github.com/david44hello/paper_fejes-toth-1979-strong-solidity-7-3/tree/v1.00/lean)  
**Palomar Registration (5 selected statements on tag `v1.01`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000005&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000005&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_fejes-toth-1979-strong-solidity-7-3/tree/main/timestamps](https://github.com/david44hello/paper_fejes-toth-1979-strong-solidity-7-3/tree/main/timestamps)

## Summary

A packing of open circular discs in the sphere, Euclidean plane, or hyperbolic plane is solid if no finite subset can be rearranged so as to form, together with the rest, a packing not congruent to the original one; it is strongly solid if it remains solid after any one circle is removed. L. Fejes Tóth conjectured that the face-incircles of the regular trihedral tiling {p,3} form a strongly solid packing for every p >= 6. A. Bezdek (1979) proved the conjecture for all p >= 8, leaving p = 6 (Euclidean) and p = 7 (hyperbolic) open. We prove that the face-incircles of {7,3} form a strongly solid packing, leaving the Euclidean hexagonal packing {6,3} as the sole remaining open case. Combining this with an exact evaluation of the grade of saturatedness g_7 = 3, we obtain the order of solidity k_7 = 1 = g_7 - 2, settling L. Fejes Tóth's (1980) order-of-solidity formula at p = 7.

## Lean 4 Formalization

These results are verified in Lean 4 using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at [PALOMAR-2026-11-29-000005 (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000005&version=1) for five selected statements.

- **Lean source (tag `v1.00`):** [tree/v1.00/lean](https://github.com/david44hello/paper_fejes-toth-1979-strong-solidity-7-3/tree/v1.00/lean)
- **Scope details:** The comparison on tag `v1.00` covers all 43 statements of this focused paper, proved unconditionally from Lean's three standard axioms with zero custom axioms. The Palomar registration on tag `v1.01` covers Theorem 1.1, Corollary 1.2, the tiling certification, and the two equivalences for packing and overlap of open discs. The Euclidean case remains open.

## Contents

- `paper/Goel_Fejes_Toth_1979_strong_solidity_7_3_v2.pdf` — Focused preprint (v2, 16 pages; mathematics unchanged from v1.00).
- `paper/tex/` — Complete LaTeX source (`Goel_Fejes_Toth_1979_strong_solidity_7_3_v2.tex` and `figures/`).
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
