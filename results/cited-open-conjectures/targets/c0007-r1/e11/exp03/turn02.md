REPORT:
**No counterexample. These period-6 and period-7 rules cannot refute Conjecture 4.22 at \(\ell=4\), for any prefix length.** A counterexample would require \(2n>7\alpha(n)\). None of the 27,433,728 rule–prefix pairs tested through \(n=84\) satisfied this inequality. Every rule avoids blue \(\mathrm{AP}_4\): on \(a<b<c<d\), a short blue \(bd\) rules out blue \(bc\), and a long blue \(bd\) rules out blue \(ad\).

| Period | Rules tested | Minimum \(\alpha(42)\) | Minimum \(\alpha(84)\) | Maximum \(2n-7\alpha(n)\), \(15\le n\le84\) |
|---|---:|---:|---:|---|
| 6 | 46,656 | 15 | 29 | \(-6\), only at \(n=18\) |
| 7 | 279,936 | 14 | 28 | \(-6\), only at \(n=18\) |

The last-six-vertex independence DP gives an **all-length exclusion**. For \(n>84\), take 14 independent vertices in the first 42, skip six vertices, and take a maximum independent set in the remaining \(n-48\). No blue edge crosses the gap. The suffix uses a rotation of an enumerated rule, so induction gives \(7\alpha(n)\ge 7\cdot14+2(n-48)=2n+2\).

The peak has a hand-checkable example: on 18 vertices, colour exactly distances 3 and 6 blue. Each residue class modulo 3 consists of six vertices, from which at most two can be selected independently; exactly six pairs attain two. Thus \(\alpha=6\), with \(6^3=216\) maximum independent sets. This gives \(k=7\) on 18 vertices, short of the conjectured 22. The exclusion settles this family, not the conjecture.
