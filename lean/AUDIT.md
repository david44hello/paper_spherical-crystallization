# Kernel axiom audit

Lean reported dependencies for 13 distinct declarations in 13 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SphericalCrystallization.corollary_1_2_gruber_sphere` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.epstein_zeta_continuation` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.equation_1_12` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.leech_lattice_exists` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.proposition_1_5_disk` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.t08_universal_local_lattice_crystallization` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.t09_part5_discrepancy_to_near_optimal` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.theorem_1_1_hexagonal` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.theorem_1_1_local_crystallization` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.theorem_1_1_uniform_distribution` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.theorem_1_4_critical_energy` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.theorem_1_4_critical_energy_sphere` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.theorem_1_4_hypersingular_energy` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
