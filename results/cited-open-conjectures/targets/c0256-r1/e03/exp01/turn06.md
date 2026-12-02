REPORT:

**The simultaneous-step hypothesis holds. No size-161 cube-free set exists in \(\mathbb Z_{256}\); the exact maximum is \(160=5\cdot256/8\).** This supports the conjecture but does not settle it for larger powers of two.

Using the supplied modulus-128 result and odd-count reduction, a size-161 set need only be tested at \(81\le o=|J|\le85\). Call an unsigned step \(k\) active if no \(j,j+k,j+2k\) all lie in \(J\). I computed the graph joining two steps when some weight-\(o\) mask permits both. Any simultaneously active set must be a clique, even though a clique need not have a common mask.

| \(o\) | Even count \(e\) | Active steps required | Pair-graph edges | Largest clique by normalized base \(1,2,4\) |
|---:|---:|---:|---:|:---|
| 81 | 80 | 9 | 648 | 7, 3, 1 |
| 82 | 79 | 9 | 520 | 7, 3, 1 |
| 83 | 78 | 8 | 264 | 7, 3, 1 |
| 84 | 77 | 8 | 168 | 7, 3, 1 |
| 85 | 76 | 7 | 0 | 1, 0, 0 |

The required count follows directly from \(B_3(2k,2k,2j+1)\): whenever \(k,2k\in E\), step \(k\) must be active. At least 33 even indices belong to \(E\), so their 66 or more halves intersect \(E\) in at least \(e-62\) indices. Identifying signs leaves at least \(\lceil(e-62)/2\rceil\) steps. Orders below 32 cannot support 81 selected positions: an order-\(L\) cycle permits at most \(\lfloor2L/3\rfloor\) selections.

For each pair \(a,b\), the exact Boolean test used \(h=\gcd(128,a,b)\). Some coset modulo \(h\) must contain at least \(\lceil o/h\rceil\) selections; conversely, any such local mask permitting both steps can be copied to every coset and thinned to weight \(o\). I normalized an odd reduced step to 1, tested both progression constraints, then exhaustively enumerated cliques. **Every clique maximum is below the required count**, so no phase of \(J\) survives to the even-set completion stage.

The matching lower-bound set is \(A=\{a\in\mathbb Z_{256}:a\bmod8\in\{1,3,4,5,7\}\}\). It has 160 residues. The exact count of ordered triples in \(A^3\), including repetitions, whose three pair sums and total also lie in \(A\) is **0**.
