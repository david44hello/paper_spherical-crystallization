# Gruber's Hexagonal Conjecture Holds on Spheres and Fails on Disks

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/DWBPH.KPUGR  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25709239  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25290764  
**Hexagon Math:** https://hexagonmath.org/2612.02883

## Abstract

Thomson's problem asks how N repelling charges arrange themselves on the sphere S². In 2000 Gruber conjectured that, as N → ∞, the minimizers form an asymptotically regular hexagonal pattern. We prove this conjecture and its analogues in dimensions 8 and 24. Let d ∈ {2, 8, 24} and let M be a nonempty compact smooth d-dimensional submanifold of Euclidean space whose Euclidean symmetries act transitively on it. Nearly optimal N-point configurations for the Riesz s-energy (s > −2, s ≠ 0) or the logarithmic energy on S^d, and for the Riesz s-energy with s ≥ d on every such M, are uniformly distributed and, around all but o(N) points, close to a copy of the triangular, E₈ or Leech lattice, respectively. We also find the N² term of the energy at s = d, conjectured on S^d by Brauchart, Hardin and Saff. Finally, Gruber's analogous conjecture for planar domains fails on the disk.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_spherical-crystallization/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). Theorem 1.1, Corollary 1.2, Theorem 1.4 with the value (1.12), and Proposition 1.5 are proved in Lean, with no step of this paper assumed. For d = 2, and so for Corollary 1.2, nothing is assumed: the universal optimality of the triangular lattice for Gaussians (OpenAI, "An atomic certificate for triangular-lattice universal optimality", 2026, Theorem 1.1) is proved as well, with public Lean files of that work, which are part of our source. For d = 8 and d = 24, Theorems 1.1 and 1.4 are proved from published theorems, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): the universal optimality of Λ_d for Gaussians among periodic sets (Cohn, Kumar, Miller, Radchenko and Viazovska, Ann. of Math. 196, 2022, Theorem 1.4) and, only for Theorem 1.1(2), the uniqueness of the lattice (Corollary 1.5 there). In Lean, Theorem 1.1 holds for every s > -2, s ≠ 0, and for the logarithmic energy on every M. The continuation of Z_Λ and the existence of the Leech lattice are proved as well. The decimal value in (1.12) is proved to ten places. Not formalized: that shortest paths below the injectivity radius are unique, the residue of Z_Λ, Theorem 5.1 as a separate statement, the last remark of Theorem 5.7, the bound 77.6% in Figure 1, the point sets of Figure 3, and Section 7.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000087&version=2

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_spherical-crystallization/

## Contents

- `paper/spherical_crystallization_v4.pdf`: the paper (v4, 30 pages).
- `paper/spherical_crystallization_v4.tex`: its LaTeX source.
- `paper/fig1_before_after_A.pdf, paper/fig2_mechanism_A.pdf, paper/fig3_point_sets_A.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_spherical-crystallization/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_spherical-crystallization/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:50:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_spherical-crystallization/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_spherical-crystallization/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:42:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981394** (`2026-12-24 04:56:01 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_spherical-crystallization/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_spherical-crystallization/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 08:11:05 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981967** (`2026-12-28 08:29:13 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
