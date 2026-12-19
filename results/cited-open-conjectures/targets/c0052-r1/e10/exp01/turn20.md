REPORT:

No counterexample was found. The curvature hypothesis looks promising: **all 626,232 anchor zeros** across all 185,688 nonvacuous adjacent-row pairs from the 32,767 compositions of sizes \(1\)–\(15\) satisfied \(f_{i-1}''/f_{i-1}<0\), strictly. A separate rational-bracketing test certified another 81,664 anchors in 144 selected compositions of sizes \(18\)–\(125\). This favors the conjecture but does not prove it.

The test used \(s=\cos(2\theta)\). For a row \(P\) of nominal degree \(D\), put \(K(s)=(1+s)^D P((s-1)/(s+1))\). After removing the common trigonometric factor, the curvature ratio is \(C/K\), where
\[
C=4\big[(1-s^2)K''-(1+2\beta)sK'-\beta K\big].
\]
The exhaustive search used signed polynomial remainders in \(s^2\) to count the signs of \(KC\) at the noncentral anchors and evaluated \(s=0\) separately. Thus the strict signs do not depend on floating-point root estimates.

**Rebuildable example.** For \(M=\{1^8\}\) and \(i=1\), the tree rows are
\[
P_0=1+64t+200t^2+64t^3+t^4,\qquad P_1=20(t+1)(t^2+19t+1).
\]
The transformed anchor polynomial is proportional to \(s(21s^2-17)\). For the preceding row take \(K=37-194s^2+165s^4\); then \(C=-1552+11024s^2-10560s^4\). The exact ratio is \(-1552/37\) at \(s=0\) and \(-2768/73\) at both roots with \(s^2=17/21\).

**Beyond the finite search**, exact insertion certificates gave strict negativity at every central anchor, and at every anchor of nominal degree \(d=n-i\le3\), for arbitrary compositions. For \(d=4\), rational cuts separating the anchors from the preceding row’s inflection points certified every composition of size \(N\ge18\); sizes 16 and 17 were sampled, not exhaustively settled by this test.

The large-size trend is toward the harmonic value \(-L^2\), where \(L=2(d+1+\beta)\). For example, on the one-block family \(M=\{1^{2h}\}\), \(i=h-2\), both noncentral anchors give exactly
\[
\frac{f_{i-1}''}{f_{i-1}}=-36+\frac{120}{h^2+2}\qquad(h\ge3).
\]
A uniform estimate also gives strict negativity for arbitrary preceding compositions when the **last block of the tested prefix** has multiplicity \(r\ge32L^2\). What remains open is the curvature sign for unrestricted compositions and anchor degrees; no tested case required falling back to the weaker threshold \(f_{i-1}''/f_{i-1}<L\).
