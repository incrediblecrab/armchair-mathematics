REPORT: No counterexample found. The hypothesis works as a finite reduction: **every \(c\ge10\) is excluded**, and for \(6\le c\le9\) every cycle length \(ck\ge55\) is excluded. The smallest triple left by the tests, measured by ambient order \(cr\), is **\((c,r,k)=(7,5,2)\)** on 35 vertices. This is a search target, not a candidate orientation.

**Transversal density.** Let \(p\) be the probability of a source or sink, and \(q\) the probability of a nonstrong transversal with neither. Put \(A=c(c-1)/4\) and \(D=3c(c-3)/4\). The directed-cut bound gives \(S\ge A\) on the first event and \(S\ge D\) on the second. Thus \(Ap+Dq\le E[S]\le A\). Charging the events separately, rather than adding their probability bounds, gives
\[
1-p-q\ge(1-p)(1-A/D)
\ge\left(1-\frac{2c}{2^{c-1}}\right)
   \left(1-\frac{c-1}{3(c-3)}\right).
\]
Both factors increase for \(c\ge6\), giving the claimed minimum \(5/18\). For \(c=5\), \(q=0\) gives \(3/8\). As an independent check, enumeration of all 32,768 labeled six-vertex tournaments gave 22,320 strong, 10,368 with a source or sink, and 80 in the other cut regime. The minimum \(4S\) in the two cut regimes was exactly 30 and 54, respectively.

**Cycle-length cutoff.** Write \(m=(c-1)k\). Since each selected vertex has total degree \(m\), Proposition 2.5 applies exactly when the minimum semidegree is at least \(L=\lceil((c+1)k-2)/4\rceil\). Conditional on a root being selected, Hoeffding with the first failing degree \(L-1\) gives the union bound
\[
2ck\exp\!\left(-\frac{(m-2L+2)^2}{2m}\right).
\]
This already excludes all \(ck\ge221\) for \(c\ge5\), without an unspecified oriented-Dirac threshold.

An exact tail computation lowered the cutoff to **131 for \(c\ge5\)** and **55 for \(c\ge6\)**. Each class hypergeometric count has a real-rooted probability generating polynomial, so the root outdegree is a sum of \(m\) independent Bernoullis in law, of total mean \(m/2\). To maximize its lower tail, it suffices to test deterministic zeros, deterministic ones, and a single common probability for all remaining trials: at fixed sum of two probabilities the tail is affine in their product, so unequal interior probabilities at a maximum can be moved to a boundary without loss. Across 342 relevant \((m,L-1)\) cases, exact comparison of 338,218 such laws found **no** tail larger than the fair binomial tail. The pairs not excluded by concentration, omitting the known \(k=1\), were:

| \(c\) | Remaining \(k\) |
|---|---|
| 5 | \(2,\ldots,24,\ 26\) |
| 6 | \(2,\ldots,9\) |
| 7 | \(2,\ldots,6\) |
| 8 | \(3,4\) |
| 9 | \(2\) |

**All-larger-\(r\) certificate.** Take \(B=(c-1)!\), let \(\delta\) be the density bound above, and set \(a=\delta/B\). Assign each successful anchor to one closing path bin on its outside transversal. The outside transversals partition into \(r^{c-2}\) matchings by fixing label offsets modulo \(r\). If a \(k\)-set of anchors shares a bin on \(k\) transversals of one matching, their disjoint paths link those anchors cyclically. Thus absence caps incidences at \((k-1)\binom rk r^{c-2}\), while convexity gives at least \(Br^{c-1}\binom{\lfloor ar\rfloor}{k}\).

An explicit threshold valid for **every** \(r\ge R\) is
\[
R=\left\lfloor\frac{k-1}{B a^k}+\frac{k(k+1)}{2a}\right\rfloor+1.
\]
Indeed, the ratio \(\binom{\lfloor ar\rfloor}{k}/\binom rk\) is at least \(a^k(1-k(k+1)/(2ar))\) in this range. Checking the right endpoints of constant-\(\lfloor ar\rfloor\) intervals sharpens the factorial-bin threshold to exactly **2,592** at \((c,k)=(6,2)\) and **9,216** at \((7,2)\). These are last-failure-plus-one thresholds, not merely first successes. Using only necessary path endpoints reduces them to **108** and **116**, respectively.

**Smallest remaining case.** At \((7,4,2)\) the single-root union bound narrowly fails, at \(3899/3888\). Counting the two selected roots of each class together gives at most \(6604\) bad choices out of \(6^6\) per class, hence a total bound \(7\cdot6604/6^6=11557/11664<1\). At **\((7,5,2)\)** the single-root bound is \(58023/50000>1\), attained at neighbor-count profile \((2,2,2,3,3,3)\); the bin test is also inconclusive. If minimizing \(c\) first rather than \(cr\), the first remaining triple is **\((6,8,3)\)**, with bound \(75357/67228>1\). Neither failed bound certifies a missing cycle.
