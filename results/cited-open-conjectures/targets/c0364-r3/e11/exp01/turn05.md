REPORT:

**No counterexample: the minimum LR coefficient is exactly four in the relative interior of each of the six gap cones.** The hive fiber has dimension three in every case, as predicted, but no interior integral boundary has only three tableaux. This rules out the proposed hypothesis without a gap-size cutoff; it does not settle KTT on the cone boundaries or in general.

The table lists every height-one Hilbert generator. Each string gives the eight successive gaps: one for \(\lambda\), three for \(\mu\), and four for \(\nu\). Set \(\lambda_{10}=\mu_{10}=0\) and determine \(\nu_{10}\) by size balance. **Each of the 14 listed generators has exactly four LR tableaux**, by exhaustive enumeration, with the same counts after swapping \(\lambda,\mu\).

| Middle block order | Gap facets | Height-zero generators | Height-one generators |
|---|---:|---:|---|
| 2233 | 36 | 13 | `42222122`, `51332222`, `52231222` |
| 2323 | 32 | 12 | `42221222`, `42222121` |
| 2332 | 32 | 11 | `42221221` |
| 3223 | 36 | 13 | `42221221`, `42222222`, `53132222` |
| 3232 | 32 | 12 | `42221212`, `42222221` |
| 3322 | 36 | 13 | `42222212`, `53222221`, `53312222` |

**Why the list is exhaustive:** Exact elimination of the hive equalities left three free hive coordinates over each relative interior. After projection and primitive facet normalization in the size-balance lattice, the six lifted cones were covered by \(38,16,8,38,16,38\) simplicial cones, respectively. Every simplex had lattice index one, so its primitive rays generate all its lattice points. Thus every interior integral boundary decomposes as one listed height-one generator plus a feasible height-zero boundary. Saturation supplies an integral hive for the latter; adding it preserves the four distinct hives of the generator.

The four tableaux at **every** generator were also affinely independent in row-count coordinates. Consequently every tested interior boundary has at least \(\binom{M+3}{3}\) tableaux at stretch \(M\): the sums of \(M\) of its four translated hives are all distinct for distinct multiplicity vectors. The cubic growth is present; it starts at four, not three.
