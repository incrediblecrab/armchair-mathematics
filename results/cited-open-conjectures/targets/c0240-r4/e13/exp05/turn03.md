REPORT:

No counterexample exists in this homometric family. For every odd \(q\ge13\), every \(5\le a\le q-2\), and both signs, the exact maximum is **512**. Only the principal families attain it, giving density \(512/2^{2q}=2^{-|B|}\).

The predicted higher-order difference is real. At \((q,a)=(13,5)\), the hole \(\{0,2,5\}\) has witness shifts \(\{0,13,25\}\) for \(+\) and \(\{4\}\) for \(-\), despite identical pair overlaps. Both signs nevertheless have the same largest pool with minimum witness count at least three: **124**. Across all parameters that peak reached **180**, attained for both signs at \((13,11)\). Only 8 of the 122 paired equality patterns had different peaks; at \((13,7)\) they were 158 versus 155.

**Exact certificate.** Write \(W(X)=\{t:X\subseteq D+t\}\). Choose a nonempty family hole \(X\) minimizing \(m=|W(X)|\), and translate it to contain \(0\). Every family hole \(Y\) must satisfy \(|W(Y)|\ge m\) and \(W(Y)\cap W(X)\ne\varnothing\). Enumerating distinct subholes of the nine blocks \(D-d\), \(d\in D\), therefore covers every candidate. The largest such pool, over all parameters and anchors, was:

| Minimum witness count \(m\) | 2 | 3 | 4 | 5 | 6 | 7, 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Maximum pool size, either sign | 320 | 180 | 91 | 87 | 36 | no anchor | 35 |

These are upper bounds, not assumed compatible counts. For \(m=1\), every hole lies in the anchor’s unique block. All 512 subholes of that block are mutually compatible, certifying attainment.

**Why the finite computation covers all \(q\).** Normalized points have labels \(d_i-d_j\), and their witnesses have labels \(d_i-d_j-d_k\), so labeled triple-sum equalities determine the census. Enumerating odd \(13\le q\le61\) gave 122 patterns per sign. Above \(q=54\), a nongeneric equality requires a line \(ba+c=hq\), with \(1\le b\le3\), \(|c|\le9\), and \(0\le h\le b\). Two distinct nonparallel lines can meet only at \(q\le|bc'-b'c|\le54\). Thus at larger \(q\) only one line can matter; \(q=55,57,59\) cover its possible odd residue classes modulo \(2b\). All 46 large-\(q\) patterns per sign, including the generic one, occurred in the enumeration. This rules out the proposed family, not counterexamples for other \(B\).
