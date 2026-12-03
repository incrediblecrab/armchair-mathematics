REPORT:

The coefficient obstruction holds for every prime \(p=6k+5>11\). **Any three rows covering all quadratic nonresidues must include an index at least \(2k+4\).** This rules out a counterexample at the proposed cutoff, but does not settle Conjecture 1.7 for the full set of rows.

Put \(m=3k+2\) and \(R=2k+3\). Through row \(R\), only \(Q_R,Q_{R-1}\) have degree \(k+1\), and only \(Q_{R-2},Q_{R-3}\) have degree \(k\). Thus a triple can reach degree \(m\) only by taking \(B=Q_RQ_{R-1}Q_{R-h}\) with \(h=2\) or \(3\); both products have degree exactly \(m\). If either covered all nonresidues, \(C^m+1\) would divide \(B\), since its \(m\) distinct roots are precisely the nonresidues. As \(B(1)=1\), this forces \(B=(C^m+1)/2\), hence \(D:=4B'(1)-2m=0\) in \(\mathbb F_p\).

Differentiating \(P_r(X)=X^{r\bmod 2}Q_r(X^2)\) at \(1\) gives \(4Q'_r(1)=r(r+1)-2(r\bmod 2)\). Summing over the three rows gives the exact certificate, before reduction:
\[
3D=
\begin{cases}
(p+1)^2,&h=2,\\
p^2+11,&h=3.
\end{cases}
\]
The residues are \(1\) and \(11\), respectively, both nonzero for every \(p>11\). An independent computation from the Legendre coefficients confirmed both residues for all 84 primes in the family below \(1000\).
