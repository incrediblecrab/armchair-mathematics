REPORT:

**No counterexample exists for \(k\in\{4,5\}\), \(n=s+k+1\), and any \(s\ge4\).** Of 414 degree-eligible constructions, all were target-free, but none was saturated. The closest candidate gained a copy after only 4 of its 11 missing-edge additions.

| \(k\) | \(s\) | \(n\) | Target-free constructions | Successful additions per construction: count |
|---:|---:|---:|---:|---|
| 4 | 4 | 9 | 52 | 1: 36, 2: 16 |
| 4 | 5 | 10 | 10 | 1: 10 |
| 5 | 4 | 10 | 242 | 1: 238, 2: 2, 4: 2 |
| 5 | 5 | 11 | 95 | 1: 95 |
| 5 | 6 | 12 | 15 | 1: 15 |

The counts are for labeled constructions with the initial path order and spare vertex fixed, not isomorphism classes. For each complement \(F\), the test tried every omitted vertex. All endpoints of the remaining complement edges had to fit on the \(k\) path vertices, and some ordering of those vertices had to avoid every remaining complement edge between consecutive vertices. This tests for a **subgraph**, not an induced copy. The test was repeated for every \(F-g\), \(g\in E(F)\).

**Why the search is exhaustive.** Direct enumeration under the missing-edge definition gave \(\operatorname{sat}(5,P_4)=4\) and \(\operatorname{sat}(6,P_5)=5\), so beating the conjecture requires at least 7 or 11 missing edges, respectively. A least-\(s\) counterexample has no universal vertex by Proposition 2.4 and the \(s=3\) theorem. Proposition 2.5 then gives \(\delta(G)\ge s+1\): at degree \(s\), the entire neighborhood would be an \(s\)-clique adjacent to every nonneighbor, making its vertices universal. Thus \(F\) has no isolates and \(\Delta(F)\le k-1\).

For any \(g\in E(F)\), a saturation witness omits one vertex \(x\), leaving at most \(|E(\overline{P_k})|\) edges in \(F-g-x\). Hence \(|E(F)|\le 1+(k-1)+|E(\overline{P_k})|\), exactly 7 or 11. Equality forces \(F-g-x\cong\overline{P_k}\cup sK_1\), with \(d_F(x)=k-1\) and \(g\) not incident to \(x\). All \(s\) isolates must meet \(x\) or \(g\), so \(s\le k+1\). These are precisely the constructions and parameter rows tested.

Together with the paper’s upper bound, this gives the exact saturation number \(\binom n2-6\) for \(k=4\) and \(\binom n2-10\) for \(k=5\) in the one-spare-vertex case. The computation does not decide the conjecture outside this slice.
