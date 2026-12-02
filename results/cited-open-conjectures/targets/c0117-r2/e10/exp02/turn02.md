REPORT:

**No counterexample exists in the slab \(129\le n\le255\).** Scanning every \(1\le m\le n\) in increasing gap \(g=n-m\) covered 127 diagonal and 24,257 off-diagonal pairs. Across all degrees \(0\le d\le m+n\), exactly **7,217,918 coefficients were positive, 97,282 were zero, and none were negative**.

The scan gave a sharp margin: for every tested \(m\ge2\), each coefficient of \(P_{m-1}P_{n+1}-P_mP_n\) in degrees \(3\le d<m+n\) was at least \(2(g+1)\), with equality at \(d=m+n-1\). The only zeros were at \(d=0,1,2,m+n\). For \(m=1\), every degree from \(1\) through \(n\) was positive.

The computation reconstructed \(P_0,\ldots,P_{256}\) using Gessel’s recurrence through width 127 and the stable-deficit formula above that width. Every row matched its factorial total and Catalan cumulative width-two count. Products used base \(Q=2^{3376}>2(256!)^2\), so guarded subtraction tested each coefficient exactly without inter-degree borrowing.

The strong-only failure hypothesis is ruled out in this slab. Combined with the earlier scan through \(n=128\), any counterexample must have **\(n\ge256\)**; the unrestricted conjecture remains open.
