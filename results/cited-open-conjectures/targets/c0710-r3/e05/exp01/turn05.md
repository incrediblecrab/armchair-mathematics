REPORT:

**The Chabauty test succeeds: the six indices \(T=\{0,1,11,13,30,45\}\) cannot all be squares in any nonconstant integer arithmetic progression.** This excludes the supplied 13-index survivor \(S\). It does not produce a counterexample or prove \(Q(57)=12\).

**Rank certificate.** Put \(L=193050\). The substitution \(X=L/t,\ Y=L^2y/t^3\) gives the quintic \(Y^2=f(X)=\prod_{e\in E}(X-e)\), where
\[
E=(-193050,-17550,-14850,-6435,-4290).
\]
The two original infinities become \(P_\pm=(0,\pm L^2)\). Write \(D=[P_+-\infty]\) on the quintic Jacobian. Split 2-descent used four squareclass coordinates supported on \(\{-1,2,3,5,11,13,17,19,29\}\), with the fifth coordinate their product. Hilbert-pairing constraints from the branch divisors and \(D\) had binary rank 28. Local points with \((p,X)=(2,4),(11,-44),(13,5)\) raised it to 31. The resulting nullity was \(36-31=5\), and the known global images spanned five dimensions. Subtracting the four dimensions of rational 2-torsion gives **Jacobian rank exactly one**.

**Disk certificate at 7.** The reduction of \(D\) has order 6. The Mumford pairs modulo 49 are
\[
2D=(X^2,39X+2),\qquad 8D=(X^2+7X+28,11X+9).
\]
For \((\omega_0,\omega_1)=(1,X)dX/(2Y)\), put \(\ell_i=\langle\log(6D),\omega_i\rangle/7\). The change in the linear and constant coefficients of the first Mumford polynomial, divided by 7, is \((1,4)\bmod 7\). Since \(1/(2Y)=2+3X\bmod(7,X^2)\) at \(P_+\), this gives \((\ell_0,\ell_1)=(0,6)\bmod 7\). Thus the annihilator \(\ell_1\omega_0-\ell_0\omega_1\) reduces to \(6\,dX/(2Y)\), nonzero at **both** \(P_+\) and \(P_-\). Its integral consequently has a unique zero in each of those disks, namely the known rational point.

**Why this excludes \(T\).** Its six residues modulo 7 are distinct, but only four residues are squares, so \(7\mid q\). If also \(7\mid a\), the square terms \(a,a+q\) force \(49\mid a,q\); divide through by 49 and repeat. After normalization \(7\nmid a\), so a realization would give a rational point with \(X=Lq/a\) **nonzero** and divisible by 7. It would lie in one of the two certified disks without being its known point.

In \([0,56]\) this excludes all 24 placements \(b+T\) and \(b+(45-T)\), \(0\le b\le11\). Exactly **2,777,863,340** distinct 13-subsets contain at least one, before overlap with earlier filters. The benchmark remains \(Q(57;24,1)=12\); no progression beating it was found.
