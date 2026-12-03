REPORT:

**No order-35 counterexample exists.** For every \(B\subseteq\mathbb Z/35\mathbb Z\) with \(8\le |B|\le25\), the exact maximum family size is \(2^{35-|B|}\). Together with the cases in the research log, this closes order 35. A least-order counterexample would now have to be odd and at least 37.

| Exact screening stage | Affine classes remaining |
|---|---:|
| All classes with \(8\le |B|\le25\) | 40,803,728 |
| \(3N_1>2^{c+1}\) | 6,652 |
| Also \(3N_2>2^c\) | 6,652 |
| A feasible minimum mask size \(r\) with enough holes covered by its \(r\) witnesses | 228 |
| Exact compatible neighborhood of a minimum mask has more than \(2^c\) holes | 91 |
| Compatibility within each translation orbit of masks still permits a surplus | 18 |
| Not ruled out by a verified binary matrix | **0** |

The first-moment test alone excluded **40,797,076 classes**. The second strict inequality excluded none beyond it. I also checked the two-translate premise: all 39,831 low-distance representative pairs passed the matching bound. In the remaining cases, a failed matching would force the shift distances to sum to at most 144, whereas their exact sum is \(|B|(35-|B|)\ge216\).

For each of the last 18 classes, a binary \(|B|\times35\) matrix had full rank on **every** \(B+t\), verified on all 630 restrictions. Thus no nonzero row-space word vanishes on a translate of \(B\). Two family indicators agree on a translate contained in their intersection, so they cannot occupy the same row-space coset. This gives the upper bound \(2^c\); all supersets of \(B\) attain it.

For example, \(B=\{4,9,14,19,24,28,29,34\}\) passes both tests with \(N_1=424{,}673{,}280\) and \(N_2=637{,}243{,}392\), yet its exact maximum is \(2^{27}\), not a surplus. The hypothesis was effective as an exclusion test. The evidence favors the conjectured density, without proving it for arbitrary orders.
