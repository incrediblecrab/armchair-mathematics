REPORT:

**No counterexample: the named pattern \(U\) is impossible at every height.** In fact, its eight-index subset \(B=(0,1,3,11,22,25,32,36)\) cannot consist of squares in any integer progression with \(q\ne0\), even counting zero. This excludes all four placements of \(U\) and all 42 translates and reflections of \(B\) in \([0,56]\). The benchmark has exactly 12 hits, at \(0,1,2,5,7,12,15,22,26,35,40,51\). The result favors the conjecture but does not establish \(Q(57)=12\).

**The genus-three certificate.** Of the 272 pairs \((a,q)\bmod17\) with \(q\ne0\bmod17\), none gives square residues at all of \(0,1,3,11,22\). Thus \(17\mid q\). After removing common square factors, \(17\nmid a\): otherwise the squares \(a,a+q\) would both be divisible by \(17^2\). Hence \(s=q/a\in17\mathbf Z_{17}\).

Put \(K=17787000\) and \(X=-Ks/(1+11s)\). A realization of \(B\) gives a rational point on
\[
Y^2=\prod_{i\in B\setminus\{11\}}\left(X+\frac K{11-i}\right)
\]
in one of the disks of \(P_\pm=(0,\pm K^3/2)\), which reduce to \((0,\pm4)\). The Jacobian has **rank exactly one**. In the split 2-descent, the global squareclass space had dimension 54; the independent local constraint counts at \(\infty,2,3,5,7,11,19,29,31\) were \(3,9,6,6,6,6,6,4,1\), leaving dimension 7. The rational branch classes supplied six independent Kummer images, and \(D=[P_+-\infty]\) supplied the seventh.

The reduction of \(D\) has order 134. In the basis \(X^j\,dX/(2Y)\), \(j=0,1,2\), the logarithm digit was
\[
L=\log(134D)/17\equiv(12,10,6)\pmod{17}.
\]
An independent interpolation check gave these Mumford pairs modulo 289, with coefficients in ascending order:
\[
13D=((69,79,25,1),(241,61,269)),\qquad
147D=((256,181,59,1),(122,10,167)).
\]
Since the rational logarithm span is one-dimensional, \((L_1-L_0X)dX/(2Y)\) annihilates it. Its coefficient relative to \(dX\) reduces to **14 at \(P_+\)** and **3 at \(P_-\)**. Both are units, so its integral from the disk center has valuation \(v_{17}(X)\) for every nonzero \(X\) in that disk. The integral must vanish at a rational point. Thus each disk contains only its center, forcing \(X=s=0\), contrary to \(q\ne0\).

**The genus-two test failed; the historical audit was partial.** The six-factor projection had rank 3, and two normalized logarithm digits \((1,8),(7,16)\) had determinant \(11\bmod17\), so there was no annihilating differential. The audit found no symmetric six-subset of \(U\), no match to the five reported reciprocal exclusions, and no match to the displayed join. The complete historical five-index and join tables were unavailable, so whether those cuts already excluded \(U\) remains undetermined; the genus-three exclusion does not depend on them.
