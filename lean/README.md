<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000087](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000087&version=2).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_spherical-crystallization/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Gruber's Hexagonal Conjecture Holds on Spheres and Fails on Disks

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_spherical-crystallization).

This folder proves Theorem 1.1, Corollary 1.2, Theorem 1.4 with the constant (1.12) and Proposition 1.5 of the paper, and two facts on its lattices. Together they are eleven theorems in Lean.

- **No step of the paper is assumed, and for $d = 2$ nothing at all.** Two published results of others are hypotheses for $d = 8$ and $d = 24$: the universal optimality of the $E_8$ lattice and the Leech lattice for Gaussian energies and, for one part of Theorem 1.1, the uniqueness of the best lattice up to an isometry. The [guide](WHAT_TO_READ.md) names the sources.
- All proofs use only Lean's three standard axioms.
- The one file with open proofs is `RegistryChallenge.lean`. It states the eleven compared theorems for an independent check with `lake comparator`.
- The files in `SphericalCrystallization/External` are by other authors: three from [Tau Ceti](https://github.com/TauCetiProject/TauCeti), three adapted from Google DeepMind's [Formal Papers](https://github.com/google-deepmind/formal-papers), and the 225 files in the folder `Triangular` from https://github.com/openai/math. `../NOTICE` has the details.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` has one line on the scope of each statement, and [AUDIT_NOTES.md](AUDIT_NOTES.md) has further notes.

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. The comparator checks that the library proves exactly the statements of the challenge.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
