REPORT:

No counterexample exists in the proposed family. For all 35 ordered pairs \((a,c)\) and every \(L\ge100,\ n>10L\), the exact rank-at-most-three maximum is \(\sum_{r=0}^3\binom{a+c}{r}\). For \((4,5)\), that is **130 holes**, well below the 513 needed for a counterexample.

| \(d=a+c\) | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Exact maximum | 26 | 42 | 64 | 93 | 130 | 176 | 232 |
| Surplus over \(2^d\) | −6 | −22 | −64 | −163 | −382 | −848 | −1816 |

**Exact certificate.** Downward-close the holes and translate an active vertex to \(0\). Compatibility with \(\{0\}\) puts every active point in \(X=D-D\). In formal coordinates \(iL+j\), color that point by \(ai+j\bmod d\). The two runs of \(D\) receive colors \(0,\ldots,a-1\) and \(a,\ldots,d-1\); translation adds a constant color. Thus every \(D+t\) has distinct colors wherever it meets \(X\). This is a local coloring: the coordinate bounds prevent wraparound in the containment tests, so it does not require \(d\mid n\).

Two holes with a common witness lie in one \(D+t\). If they have the same color set, they must therefore be the same hole. The computation checked this directly using the full witness masks: for \((4,5)\), the **25 singleton, 162 pair, and 498 triple** holes compatible with the anchor permit at most **9, 36, and 84** selections, respectively. All three bounds are attained simultaneously by taking the holes inside \(D\), plus the empty hole.

The same certificate is independent of rank: a compatible family injects into the \(2^d\) color subsets, and all \(2^d\) holes inside \(D\) attain the bound. So the conjectured density \(2^{-|B|}\) is **exact for these separated runs even without the rank restriction**. This does not settle the conjecture for arbitrary \(B\).
