# Kernel axiom audit

Lean reported dependencies for 17 distinct declarations in 17 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 12.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CST.sec10_2_sign_bound` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.sec10_2_sign_densities` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.sec10_4_dihedral` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.sec10_4_root_bound` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.sec10_4_support` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.sec11_6_saturation` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.thmB_inert_law` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.thmB_isogenous_second_moment` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.thmB_semicircle_moments` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.thmB_semicircle_probability` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.thmB_split_law` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.thmF_identity_covariance` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.thmF_joint_covariance` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.thmF_sign_density` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.thmG_exchanging_moments` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.thmG_split_moments` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `CST.thmG_values` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
