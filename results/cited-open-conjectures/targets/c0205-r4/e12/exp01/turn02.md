REPORT:
**The specified heavy forest admits no counterexample.** Of the 25,000 labeled \(5\times5\) blocks, 13,749 gave every heavy column degree at least five in \(B\). Only 297 survived the witness-size constraints at \(a,b\), and **none** survived witness disjointness. The obstruction is independent of the \(10\times10\) block and both diagonal matchings.

Here is the exclusion certificate, numbering heavy tails \(0,\ldots,9\) in the stated order. For a heavy edge \(uv\), let \(X_{uv}\) be a tight row set in which \(u\) is the only neighbor of \(v\), and put \(Y_{uv}=(V_{\rm col}\setminus N_B(X_{uv}))\cup\{v\}\). Then \(|X_{uv}|+|Y_{uv}|=13\). The \(X\)'s at a common head are disjoint, and the \(Y\)'s at a common tail are disjoint, by the paper’s fragment-disjointness property.

Each leaf row has four low-column neighbors. Thus a leaf witness of size at most three can meet at most two heavy columns: tightness gives at most six neighbors in total. It cannot contain a low row, since each low row meets at least three heavy columns. Sizes one and two are impossible. At size three, the other two rows must have the **same singleton** heavy neighborhood, different from the private head. Hence the only possible size-three witnesses at \(a\) are
\[
X_{0a}=\{0,3,4\},\qquad X_{1a}=\{1,3,4\}.
\]

Yet both are forced to have size three. At \(a\), the three disjoint shores \(X_{0a},X_{1a},X_{2a}\) all avoid the at least two low rows entering \(a\). The leaf shores each have size at least three, so \(|X_{2a}|\le15-2-3-3=7\); likewise \(|X_{2b}|\le7\). Conversely, \(Y_{2a}\) and \(Y_{2b}\) are disjoint and both avoid row 2’s three low-column neighbors. Their sizes sum to at most 12, giving \(|X_{2a}|+|X_{2b}|\ge26-12=14\). Both connector shores therefore have size seven, forcing both leaf shores at \(a\) to have size three. Their displayed sets intersect in \(\{3,4\}\), a contradiction.

This rules out **this forest**, not the entire \((5,10,3,13)\) profile. It is consistent with the proposed \((3,3)\)-vertex conclusion but does not settle it.
