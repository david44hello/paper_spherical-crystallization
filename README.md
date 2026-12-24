# Gruber's Hexagonal Conjecture Holds on Spheres and Fails on Disks

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25290764](https://doi.org/10.5281/zenodo.25290764)).

How do $N$ repelling charges arrange themselves on a sphere? In 2000 Gruber conjectured that for large $N$ nearly every charge has six neighbors in an almost regular hexagon. The paper proves this. It also proves the analogous pattern on many other surfaces and in dimensions 8 and 24, and it shows that the pattern with the edge length that belongs to its area fails on a flat disk.

## What is proved

Let $d$ be 2, 8 or 24, and let $M$ be a compact smooth $d$-dimensional submanifold of a Euclidean space, without boundary and not empty, such that the isometries of the Euclidean space that map $M$ to itself move every point of $M$ to every other point. The unit sphere $S^d$ is an example. The energy of $N$ points is the sum of $`|x_i - x_j|^{-s}`$ over all ordered pairs of different points, for a fixed $s > -2$, $s \neq 0$, or the logarithmic energy. For $s < 0$ the sum is maximized. *Nearly optimal* means that the difference to the optimal energy is $o(N^{1+s/d})$, or $o(N^2)$ for $s = d$, or $o(N)$ for the logarithmic energy.

1. **Local crystallization** (Theorem 1.1). Nearly optimal sets of points are uniformly distributed on $M$. After rescaling to density 1 they look, around all but $o(N)$ of the points, like a rotated or reflected copy of one lattice of covolume 1: the triangular lattice for $d = 2$, the $`E_8`$ lattice for $d = 8$ and the Leech lattice for $d = 24$. For $d = 2$ this gives the regular hexagons.
2. **Gruber's conjecture on the sphere** (Corollary 1.2). Sets of $N$ points on $S^2$ with minimal Coulomb energy are asymptotically regular hexagonal. The same is true for all the other energies above, and for sets with the smallest $L^2$ spherical cap discrepancy. Such optimal sets exist for every $N \ge 2$.
3. **The minimal energy** (Theorem 1.4). For $s = d$ the minimal energy is known up to an error $o(N^2)$. On $S^2$ the constant in front of $N^2$ is expressed by Euler's constant and two generalized Stieltjes constants, and its value is given to ten decimals. For $s > d$ the leading term is given by the zeta function of the lattice.
4. **The disk** (Proposition 1.5). On the closed unit disk no sequence of minimizers of the Coulomb energy or of the logarithmic energy has the hexagonal pattern with the edge length $\sqrt{2\pi/(\sqrt{3}N)}$ that belongs to the area of the disk.

## What is assumed

- **Universal optimality of the $`E_8`$ lattice and the Leech lattice** is used in Theorem 1.1 and Theorem 1.4 for $d = 8$ and $d = 24$: among all periodic sets of the same density these lattices have the smallest energy for every Gaussian. This is a theorem of [Cohn, Kumar, Miller, Radchenko and Viazovska](https://doi.org/10.4007/annals.2022.196.3.3).
- **Uniqueness of the best lattice** up to an isometry in dimensions 8 and 24, from the paper of Cohn and his coauthors, is used in one part of Theorem 1.1.

Both stand as hypotheses in the theorems that need them. **For $d = 2$ nothing is assumed.** So Gruber's conjecture on the sphere, the theorems on surfaces and the theorem on the disk are proved from Lean's three standard axioms alone. The universal optimality of the triangular lattice, which the results on the sphere and on surfaces need, comes from the public Lean proof at https://github.com/openai/math, which is a part of this library. No step of the paper itself is assumed in any dimension.

## What is compared

A program, `lake comparator`, checks that the library proves exactly the statements in `lean/RegistryChallenge.lean`. This file has the definitions and eleven theorems, which we call the compared theorems. It imports Mathlib only. The library `lean/SphericalCrystallization` proves the theorems, and `lean/RegistrySolution.lean` collects them.

Start with the [README of the `lean` folder](lean/README.md). It links to a guide that explains the definitions, the structure of the proofs and where they differ from the paper.

## Check it

```bash
cd lean
./scripts/check.sh
lake comparator --config comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`. The files in `lean/SphericalCrystallization/External` are by other authors, see `NOTICE`.
