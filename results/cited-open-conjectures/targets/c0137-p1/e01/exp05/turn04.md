REPORT:

No counterexample occurs for any of the eight tested balanced cores \(N\), for **any** \(D\ge1\) whose prime divisors divide \(N\). In every case \(E_N\) had no cyclotomic factors, and the non-cyclotomic part of \(\Phi_{ND}(x)+\Phi_{2ND}(x)\) is the entire sum \(2E_N(x^{2D})\), irreducible in \(\mathbb Q[x]\).

The table gives reproducible certificates. Write \(E_N(x)=x^hT(x+x^{-1})\), where \(2h=\deg E_N\). A witness \(p:b\) denotes a simple root \(b\) modulo \(p\). The last column uses \(q=2\), then the three prime divisors of \(N\) in increasing order.

| \(N\) | \(\deg E_N\) | Height | Primes used for \(T\) | \(T\) discriminant witness | \(E_N\) non-\(q\)-power witnesses |
|---:|---:|---:|---|---|---|
| 715 | 240 | 2 | 3, 5, 7 | 7:3 | 11:7, 11:7, 89:56, 79:15 |
| 1001 | 360 | 2 | 2, 3, 5 | 29:4 | 29:2, 29:2, 89:46, 131:17 |
| 1547 | 576 | 2 | 2, 3, 5 | 29:14 | 11:7, 43:2, 131:16, 409:61 |
| 1615 | 576 | 2 | 2, 3 | 23:3 | 73:13, 101:13, 409:32, 229:87 |
| 2261 | 864 | 3 | 2, 3, 5 | 29:4 | 59:24, 113:10, 239:145, 229:80 |
| 2431 | 960 | 3 | 2, 3, 5 | 23:3 | 19:14, 199:158, 131:56, 307:45 |
| 2717 | 1080 | 5 | 2, 5, 7 | 7:4 | 17:11, 419:181, 599:231, 191:95 |
| 3059 | 1188 | 3 | 2, 3, 5, 11 | 7:3 | 97:28, 197:160, 457:17, 277:12 |

For the starting case \(N=715\), the predicted coefficient is indeed \([x^{14}](\Phi_{715}+\Phi_{1430})=-4\). The irreducible factor degrees of \(T\) modulo \(3,5,7\) were respectively \((8,31,81)\), \((2,4,4,22,26,62)\), and \((1,2,17,36,64)\). Their subset sums have only \(0\) and \(120\) in common, proving \(T\) irreducible. At its simple root \(3\bmod 7\), the discriminant \(3^2-4=5\) is a nonsquare. Hensel lifting therefore rules out a square discriminant in the trace field, proving \(E_{715}\) irreducible. The other rows gave the same two conclusions using their listed primes.

For each last-column witness, \(E_N(b)=0\bmod p\), \(E_N'(b)\ne0\bmod p\), and \(b^{(p-1)/q}\ne1\bmod p\). Thus a root of \(E_N\) cannot be a \(q\)-th power in its own number field: the simple root gives an embedding into \(\mathbb Q_p\) where its residue is not a \(q\)-th power. Capelli’s criterion now covers every allowed \(2D\), including repeated odd prime powers; the exceptional case \(4\mid 2D\) never arises. Cyclotomic stripping was exhaustive by exact division, and substitution cannot introduce a root of unity when \(E_N\) has none.

The coefficient-height heuristic is **exhausted for these eight cores**: even at \(N=2717\), where the sum has height \(10\), no lift splits. This supports the conjecture on these families, not in general.
