REPORT:

**No counterexample survived.** At \((q,r,k)=(9,4,4)\), the disjoint-block filter excludes every length-68 sequence on at most fourteen distinct points of \(C_9^4\), for every choice of lifts.

| Tokens \(W\) | Profiles tested | Twelve-token misses | Block-size multisets | Profile–list pairs rejected by a full union | Remaining pairs proved unsatisfiable |
|---:|---:|---:|---:|---:|---:|
| 14 | 305,277 | 128,566 | 19 | 2,439,214 | 3,540 |
| 15 | 820,828 | 29,944 | 15 | 449,160 | 0 |
| 16 | 1,943,083 | 219 | 11 | 2,409 | 0 |

Profiles count labeled choices of doubled residues on one representative per affine cap orbit. The new \(h=14\) layer had 2,489 support orbits and respectively 729, 549, and 0 twelve-token misses. Every profile–list pair in that layer was rejected by a full union alone.

For each remaining pair, the exact search assigned \(y_i=-b_i\in\mathbb F_3^4\), requiring each nonempty subset sum to lie outside both feasible token layers \(\Sigma_{12-m}\) and \(\Sigma_{3-m}\), where \(m\) is the subset’s block mass. **Zero assignments survived.** Thus every possible block list forces a nine- or 36-term zero sum; at length 68 the nine-term reduction also forces a 36-term zero sum.

In fact, the \(W=14\) row alone gives the carrier bound. Fourteen carriers leave at most 28 indices outside identical triples, so they supply at least fourteen disjoint triples. Retain exactly fourteen and treat all other 26 indices as reserves: the filter never requires reserves to be triple-free. More generally, the retained triples need only have sum zero **modulo 3**, since their divided sums are valid tokens. Any counterexample at these parameters must therefore have **at least fifteen distinct points and no fourteen disjoint residue-zero triples**. This supports the conjecture in the tested family; it does not settle it generally.
