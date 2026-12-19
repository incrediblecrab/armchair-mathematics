REPORT:
**The hypothesis is false for \(H_4^h\): the exhaustive search found zero non-Boolean collision cores.** In fact, every nice partition of a subarrangement of \(H_4^h\) is inductively factored, so this family supplies no counterexample.

Projecting onto \(h=\{x_0=0\}\) and deduplicating over \(\mathbb Q(\sqrt5)\) gave 31 hyperplanes. Their rank-two flats have sizes \(2,3,5,6\) with counts \(60,40,6,15\), respectively. The computed projective symmetry group of order 60 split the singleton choices into three orbits:

| Singleton orbit size | SAT variables | Clauses | Non-Boolean cores |
|---:|---:|---:|---:|
| 15 | 166 | 1,533 | 0 |
| 10 | 164 | 1,526 | 0 |
| 6 | 172 | 1,550 | 0 |

All three searches exhausted the omitted/red/blue assignments **without a size cutoff**. A flat through the singleton could not contain both colors. On any other flat, two or more of one color required exactly one of the opposite color. Each colored plane had to lie on a flat with at least two planes of the opposite color. This tests all possible non-Boolean cores: if a second block is a singleton, a collision on a plane of the remaining block would give a dependent transversal. The 4,095 independent triples are Boolean; their separation masks at every base are \(0,\ldots,7\), with bitwise-OR joins and polynomial \((1+t)^3\).

The exclusion gives more than a failed search for bad bases. Every non-Boolean nice rank-three partition here has a collision-free plane in a nonsingleton block. By Proposition 2.4 its deletion is nice and remains in the searched family, while its nice rank-two restriction is inductively factored. Iterating proves the claim, so Jambu–Paris gives **one base satisfying both conclusions** throughout this family. The general question for real nice arrangements remains unresolved by this computation.
