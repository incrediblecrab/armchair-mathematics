REPORT:

No counterexample occurs in this family. Across all **242 isomorphism classes**, the largest fractional chromatic number was **\(18/7<8/3\)**. Equivalently, the smallest achievable \(A/W\) was \(7/18\), which exceeds the counterexample threshold \(3/8\) by \(1/72\).

| Patches | Classes | \(\chi_f=5/2\) | \(\chi_f=48/19\) | \(\chi_f=38/15\) | \(\chi_f=18/7\) |
|---|---:|---:|---:|---:|---:|
| Two copies of \(P\), 32 vertices | 177 | 174 | 0 | 0 | 3 |
| \(P\) and a dodecahedron minus a face, 36 vertices | 65 | 53 | 1 | 10 | 1 |

Every class had matching exact certificates: integer vertex weights with maximum independent-set weight \(A\) recomputed over all 123 belt branches, and a distribution on independent sets with minimum vertex inclusion probability \(A/W\). All alignments of both suggested starting patterns, and all alternating alignments, gave exactly \(5/2\).

**Rebuildable extremal example.** Label the belt \(0,\ldots,9\) cyclically. Locally, \(P\) is the cycle \(0–1–2–3–4–0\) with paths \(4–5–6–0,\ 6–7–8–1,\ 8–9–10–2\). Take copies shifted by 10 and 21. Match their local ports \((3,5,7,9,10)\), respectively, to belt tuples \((0,1,2,3,4)\) and \((6,7,8,9,5)\).

Give weight one to vertices \(5,\ldots,9\) and \(21,\ldots,31\), raised to two at vertices 6 and 24; all others have weight zero. Then \(W=18\). Of the 123 belt branches, 26 have optimum 6 and 97 have optimum 7, so \(A=7\). The extremal weights thus need only **one patch and five consecutive belt vertices**.

For the matching distribution, choose uniformly from the following 18 independent-set masks, with bit \(i\) denoting vertex \(i\). Every vertex occurs at least seven times, certifying \(\chi_f\le18/7\); the weights certify the reverse inequality.

```text
713380522 714156714 714221226 714230442 1151684949 1229231401
1246056789 1363842209 1363842209 1420970058 1421156426 2320058709
2435361428 2454334034 2504693264 2754169173 2771690756 2771690756
```

The decagon-belt hypothesis is exhausted. These results support the fractional conjecture on this family without settling it in general.
