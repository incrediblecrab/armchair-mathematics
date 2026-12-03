REPORT:
**No counterexample.** For all eight shapes \((12,9+e,7+f,5+g,4,2,1)/(9,7,5)\), the linear coefficient is exactly \(1/6006\). Every coefficient in degrees \(1\) through \(19+e+f+g\) is strictly positive; the constant term is zero.

Computing \(a=PU^{-1}\) and then \(G_j(c)\) by direct subtraction gave **zero residual in all 92 tail identities**. With \(q=1-u\), the three fixed-pivot values were
\[
(G_2(9),G_3(7),G_4(5))=(e\,u^3q^6,\ f\,u^2q^5,\ g\,u q^4).
\]
Thus the last switch really does change \(G_4(5)\) from zero to a single nonzero term. But the first free row uses only \(G_4(d)\) with \(d\le4\), so in every case
\[
(G_5(1),G_5(2),G_5(3),G_5(4))=(q+q^2+q^3,\ q^2+q^3,\ q^3,\ 0).
\]
Across all 284 tested \((e,f,g,j,c)\), clearing positive powers of \(u\) and isolating real roots found **no interior root** of any nonzero \(G_j(c)\) or \(H_j(c)-G_j(c)\). The former was strictly positive in 236 cases and identically zero in 48; the latter was strictly positive in 92 and identically zero in 192.

Independently, I counted strict inclusion chains on the 1,132 strict partitions between \((9,7,5)\) and \((12,10,8,6,4,2,1)\). If \(C_h\) counts chains of \(h\) strict inclusions to the chosen endpoint, assigning their jumps to filling thresholds gives \(F(t)=\sum_h C_h\binom{t}{h}\). Expanding this gave the coefficient signs above, and \(\sum_h(-1)^{h-1}C_h/h=1/6006\) for each endpoint, agreeing exactly with the residual integral. The cutoff-failure hypothesis is ruled out for this family; the check does not establish the general conjecture.
