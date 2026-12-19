REPORT:
No counterexample exists in the tested tetrahedral port family. The exact computation rules out all 39,936 labeled partition–multiplicity profiles with at least one contraction, for **every** nonnegative integer corridor length. This closes the hypothesis, not the general conjecture.

Let \(S=n-2R=\sum_{uv\in E}(d_u^{-1/2}-d_v^{-1/2})^2\), and let \(D\) be the largest port degree. A star centered at a degree-\(D\) port extends to a spanning tree with at least \(D\) leaves: adding a vertex never decreases the leaf count. A longest tree path uses at most two leaves, so its diameter is at most \(n-D+1\). Taking its midpoint gives \(2(\mathrm{rad}-1)\le n-D\). Thus **a counterexample requires \(S>D\)**.

| Junction contractions | Profiles | Profiles permitting \(S>2\) | Exact maximum of \(S-D\) |
|---|---:|---:|---:|
| Partial | 39,872 | 403 | \(\frac{31}{3}-5\sqrt2-2\sqrt3-\frac43\sqrt6<0\) |
| All four fully collapsed | 64 | 1 | \(7-4\sqrt6<0\) |

The enumeration covers unbounded lengths because each corridor has only three defect cases: \(L=0\) (one vertex), \(L=1\), and \(L\ge2\). Beyond length two, every added edge has degree pair \((2,2)\) and contributes zero to \(S\). After merging duplicate port incidences, the six corridor contributions were maximized independently and compared in exact radical arithmetic. Although 403 partial profiles pass the \(S>2\) test, **none passes the leaf test**; every partially contracted graph satisfies \(R-(\mathrm{rad}-1)>1.73\).
