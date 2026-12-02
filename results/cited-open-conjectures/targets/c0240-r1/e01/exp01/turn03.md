REPORT:

No counterexample exists in any of the three proposed parameter families. For every modulus \(n\) and parameter giving \(D\) the indicated size, the exact maximum is \(2^{|D|}\) members, hence density \(2^{-|B|}\). This rules out the hypothesis as a source of counterexamples; it does not settle the conjecture for arbitrary \(B\).

| Complement \(D\) | Congruence signatures checked | Exact maximum |
|---|---:|---:|
| \(\{0,1,2,r,r+1\}\) | 121 | 32 |
| \(\{0,1,2,s,2s,3s\}\) | 520 | 64 |
| \(\{0,\pm1,\pm t,\pm(t-1)\}\) | 265 | 128 |

For the two requested seeds, the upper bounds follow from counting alone. Call a translate of \(D\) containing an omission \(X=G\setminus S\) a *host* of \(X\). If \(X\) has just one host, every omission in its family lies in that host, since each pair must have a common host. Otherwise, fix a largest omission \(M\). Counting all omissions of size at most \(|M|\) that have multiple hosts and share a host with \(M\), then maximizing over \(M\) up to translation, gives **28** candidates for the \(n=13\) seed and **37** for the \(n=19\) seed. Both counts are below the respective canonical sizes **32** and **64**. Thus every extremal family for either seed consists of all supersets of one translate of \(B\).

The table covers unbounded \(n\), not just the sweep through \(32\). After translating \(M\) to contain zero, every candidate omission lies in \(L=D-D\). To test whether a union has a host, fix one point \(x\) of the union and try each \(d\in D\); the test is whether every other point \(y\) satisfies \(y-x=d'-d\) for some \(d'\in D\). Thus the graph is determined by which formal expressions in \(L+L+L\) vanish modulo \(n\). These expressions have the form \(p+qa\) in the pattern parameter \(a\). Two independent vanishing forms force \(n\) to divide their determinant, giving cutoffs \(27,54,36\), respectively. With only one vanishing direction, its signature is determined by the additive order of its primitive form, which must divide one of the finitely many multipliers present. The computation included those signatures and the no-vanishing signature.

Across all **906** signatures, every anchor pool was either already small enough or had a greedy proper coloring certifying the bound without branching. The matching lower bound in every case is the full power set of one host, taken as omissions.
