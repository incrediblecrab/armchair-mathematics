REPORT:

**No counterexample. The proposed two-line-weight spread family is ruled out for every prime power \(q\), with no cutoff on the integral weights.** In fact, at \(a=(q^2+1)u\), with spread-line weight \(u>0\) and ordinary-line weight \(v>0\), the exclusion holds for *arbitrary* plane weights, not just two values. This settles the search hypothesis, not Conjecture 1.2 in general.

The initial exact screen tested **371,269** tuples \((q,u,v,b,B)\) at \(q=2,3,4,5,7\). Not one admitted an integer heavy-plane count \(j\) with both \(V=D^3>0\) and \(Q=-\chi_M([L_D^{-1}])<0\), even before testing placements. The computation used \(D=a\alpha-\sum_L w_Lx_L-\sum_P c_Px_P\). Writing \(h_L=a-\sum_{P\supset L}c_P\), the exact formulas were
\[
V=a^3-\sum_P c_P^3-\sum_L(3h_Lw_L^2+2q w_L^3),
\qquad
Q=\binom{a-1}{3}-\sum_P\binom{c_P}{3}
+\sum_L\left[(1-h_L)\binom{w_L}{2}-2q\binom{w_L+1}{3}\right].
\]
These come from the paper’s realization identity: blow up the dual points first, then the disjoint strict lines, whose normal bundles are \(\mathcal O(-q)^{\oplus2}\). Every plane contains one spread line and \(q(q+1)\) ordinary lines, so both formulas are affine in \(j\).

**Cutoff-free certificate.** Put \(s=q^2+1,\ m=q+1,\ n=qm,\ x=v/u,\ k=1/u\). Write \(c=c_P/u\) for a normalized plane weight and \(t=\overline c\) for their mean. Definition 1.1 on flags \(\{p,P\}\) bounds \(c_P\) below by the sum of line weights in a pencil; on \(\{p,L\}\) it gives \(\sum_{P\supset L}c_P\le a+qw_L\). Applying these to ordinary lines gives
\[
\ell=1+qx\le c\le U=s+qx-q\ell,\qquad
t\le (s+qx)/m,\qquad 0<k\le x\le(q-1)/q.
\]
Set \(\widehat V=V/u^3,\ S=6Q/u^3,\ f=(S-\widehat V)/k\). The exact polynomial checks were:

- For **\(q\ge4\)** and \(nx\le3\), substituting the moment bound from \((U-c)(c-\ell)^2\ge0\) gives a nonnegative lower bound on \((U+2\ell)f+3\widehat V\). For \(nx\ge3\), substituting \(\overline{c^2}\ge t^2\) gives a nonnegative lower bound on \(f\). After writing \(q=4+d\) and mapping each parameter interval affinely to \([0,1]\), both bounds had entirely nonnegative coefficients in powers of \(d\) and Bernstein bases for the interval variables, **without subdivision**. Their multidegrees were \((12,3,1,2)\) and \((11,2,2,2)\). Since \(U+2\ell>3k\), either bound implies \(S\ge0\) when \(V>0\).
- For **\(q=3\)**, the same mixed-moment bound or the chord lower bound for the concave plane contribution certified all **38** rational boxes, at maximum bisection depth 11. For **\(q=2\)**, one further incidence constraint sufficed: with \(z_P=(c-\ell)/(U-\ell)\), planes in different spread blocks satisfy \(z_P+z_{P'}\le1\), since they meet in an ordinary line. Splitting at \(\max z_P=1/2\) gave nonnegative Bernstein certificates on both pieces without further subdivision; \(U=\ell\) is the uniform endpoint.

**Distinguished-line extension:** Of **8,937,521** screened divisors with plane weights constant on the two incidence types, **8,935,579** had \(V>0\), and none had \(Q<0\). The smallest \(Q\) among those with \(V>0\) was **15**, at \(V=72\): take \(q=2,\ a=8\), distinguished spread-line weight \(0\), other spread-line weight \(2\), ordinary-line weights \(0\) if meeting the distinguished line and \(1\) otherwise, and plane weights \(2\) if containing it and \(3\) otherwise. This extension has bounded negative-search evidence only; unlike the original family, it is not ruled out in full.
