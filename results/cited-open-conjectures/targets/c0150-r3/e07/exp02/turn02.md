REPORT:
**No counterexample.** At each link length \(1,2,3\), the single evaluation \(q=3\bmod 998244353\) distinguished all 35 weight-eight mask orbits. The second evaluation independently distinguished all 35 as well. This rules out the proposed family at orders 79, 95, and 111; it does not settle Conjecture 2.11.

The 12,870 masks give 34 colored-triple profiles under child swaps: 33 singletons and one pair. Writing \(A=1100\) and \(B=1010\), that pair is exactly \(AABB\) versus \(ABAB\). Their triple counts agree, but the number of ways to select a marked sibling pair in each of two four-site blocks in the same half is **1 versus 0**. Thus cancellation through three uncontracted switches occurs as predicted, but it does not extend to equality of the stable specializations.

The entries below are exact residues of \((S_{AABB},S_{ABAB})\), in that order, where \(S_T=\operatorname{ps}(X_T)\).

| Link length | Vertices | \(q=3\bmod 998244353\) | \(q=7\bmod 167772161\) |
|---:|---:|---:|---:|
| 1 | 79 | (142900880, 562133314) | (26826930, 136117903) |
| 2 | 95 | (981127481, 854657256) | (26983718, 75500868) |
| 3 | 111 | (573113903, 492550077) | (33383437, 103159619) |

These values used the rooted coloring recurrence \(F_v(z)=z\prod_w[L(F_w)-F_w(z)]\) over children \(w\), with \(L(z^k)=(1-q^k)^{-1}\) and \(S_T=L(F_{\rm root})\). Every denominator through \(k=111\) was invertible at both points. A mismatch therefore proves inequality of the stable specializations, and no pair survived for integer-polynomial certification.
