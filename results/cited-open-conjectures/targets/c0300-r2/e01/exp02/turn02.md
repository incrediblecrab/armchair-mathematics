REPORT:

**No counterexample exists in this search.** Among all planar graphs obtained from \(G(7,2)\) by deleting at most four edges, the largest fractional chromatic number is exactly \(13/5\), below \(8/3\) by \(1/15\). The nonplanar seed has \(\chi_f=14/5\), but its obstruction does not survive planarization.

| Edges deleted | Deletion sets tested | Planar | Inclusion-minimal planarizing sets | Isomorphism classes of minimal results, by optimal \(t\) |
|---:|---:|---:|---:|---|
| 0 | 1 | 0 | 0 | — |
| 1 | 21 | 0 | 0 | — |
| 2 | 210 | 21 | 21 | 1 at \(5/13\); 1 at \(2/5\) |
| 3 | 1,330 | 546 | 189 | 1 at \(5/13\); 15 at \(2/5\) |
| 4 | 5,985 | 4,718 | 210 | 17 at \(2/5\); 1 at \(5/12\) |

For each of the 36 classes, integer vertex weights and an independent-set distribution certified matching bounds on \(t=1/\chi_f\). The maximum independent weight was checked separately over all \(2^{14}=16{,}384\) subsets. The smallest \(t\) was \(5/13>3/8\). This also rules out all nonminimal deletions in the search: deleting more edges preserves every independent set in the certifying distribution.

**Exact certificate for a closest graph.** Delete \(a_0a_1,\ b_2b_4,\ a_2b_2\). The resulting planar graph has \(\alpha=6\) and 44 maximal independent sets. Give every vertex weight 1 except \(b_2\), of weight 0. The total weight is 13 and the maximum independent weight is 5, so no distribution can give all vertices marginal greater than \(5/13\).

For the matching bound, number \(a_i=i,\ b_i=7+i\), with bit \(v\) denoting vertex \(v\). Sample uniformly from these 13 independent-set masks, **including repetitions**:

`1234, 1234, 2857, 2857, 4948, 6730, 6921, 6980, 8747, 9364, 9380, 9380, 12819`

Every vertex occurs exactly five times except \(b_2\), which occurs eight times. Thus the minimum marginal is exactly \(5/13\). The hypothesis is dead within the four-edge limit; this does not settle the conjecture for other planar subcubic triangle-free graphs.
