REPORT:

**No counterexample.** The exact computation confirms the slack‑9 top-free hypothesis: every top-free shifted family in the requested range has cardinality at most the product maximum \(M\). **Zero parameter pairs and zero branches remain unfinished.** This rules out the tested route to a counterexample, not counterexamples to the general conjecture.

| First certificate closing the pair | Pairs |
|---|---:|
| Total top-free weight \(B\le M\) | 145,287 |
| Root bound from mutually incompatible classes | 606 |
| Bound after fixing the first selected positive-degree type | 363 |
| Exact weighted conflict-clique cover | 50 |
| **Total** | **146,306** |

The 50 remaining pairs accounted for 1,039 open branches. All had \(2\le p\le7\) and \(p\le q\le16\). The second computation covered a **superset of 75 pairs** in those ranges and closed every one at the root. The LP was used only to *find* certificates: with \(D=2^{20}\), the code checked that each cover term was a clique of pairwise incompatible vertices and that its nonnegative integer multiplicities covered each vertex \(v\) at least \(D\,w(v)\) times. A compatible family meets each such clique at most once, so \(\lfloor\sum_C m_C/D\rfloor\) is an exact cardinality bound. To replay, Turn 1 regenerates `depth1.npz`; Turn 2 with `old=None` regenerates the 75 per-pair JSON covers without needing that archive.

**A sharp near miss is \((n,p,q)=(13,2,2)\): the top-free maximum is exactly \(966\), versus \(M=968\).** Take all sets containing at least four of the first six coordinates and at most two of the last six, with coordinate 7 free. This gives \(2(1+6+15)^2=968\) sets; the two blocks guarantee two common ones and two common zeros, respectively. Exactly two members are tops: \(\{3,4,5,6,12,13\}\) and that set with 7 adjoined. Deleting them leaves a shifted top-free family of size \(966\), matching the verified cover upper bound.
