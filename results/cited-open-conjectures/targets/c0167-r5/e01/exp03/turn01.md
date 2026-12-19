REPORT:

**No counterexample exists for any of the three degree pairs, at any order.** An exact bound gives \(R>\lambda_2+1\) independently of the wiring. Thus no fixed-\(h\) switch can produce two positive eigenvalues of \(qA-pI\). This rules out the hypothesis, not a counterexample to the conjecture outside these families.

Let \(x\in(0,1)\) be the fraction of vertices of degree \(D\), and set \(t=h/(ndD)\). For these consecutive-square degree pairs, the edge sum gives \(R=n(1-t)/2\). Counting unlike-degree edges from each side gives \(dt\le x\) and \(Dt\le1-x\), hence \(t\le1/(d+D)\le1/13\).

Set \(g=D-d\), \(c=1+d+gx\), \(v=g^2x(1-x)\), and \(s=c^2+2v\). For \(P=I-J/n\), min–max and expansion of the squared Frobenius norm give
\[
\lambda_2+1\le\|P(A+I)P\|_F,\qquad
\|P(A+I)P\|_F^2=nc-s\le\frac{n^2c^2}{4s},
\]
where the last inequality is exactly \((nc-2s)^2\ge0\). It therefore suffices to show \((1-t)^2s>c^2\).

By convexity, \(c^2\le(1-x)(d+1)^2+x(D+1)^2\). Applying \(t\le x/d\) to the first term and \(t\le(1-x)/D\) to the second gives \(tc^2\le x(1-x)K\), where \(K=(d+1)^2/d+(D+1)^2/D\). Since \((1-t)^2\ge(12/13)^2>4/5\),
\[
(1-t)^2s-c^2
=2v(1-t)^2-(2-t)tc^2
\ge 2x(1-x)\left(\frac45g^2-K\right).
\]
The exact bracket values for \((4,9),(9,16),(16,25)\) are respectively **\(95/36,\ 7219/720,\ 7879/400\)**. All are positive, so every realization passes the strict inequality without an inertia search.
