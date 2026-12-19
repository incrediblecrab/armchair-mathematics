REPORT:

No counterexample. The horizontal Pieri recurrence ruled out a negative Schur coefficient in **all 2,157,705 eligible triples** \((\mu,\lambda,d)\): every three-row \(\mu=(a,b,c)\) of size \(12\le n\le20\), every \(1\le d\le2n\), and every \(\lambda\vdash n\) with \(n-\ell(\lambda)\ge5\) and \(\ell(\lambda)\ge m^*\). Of the normalized Schur coefficients, **350,867 were zero** and **1,806,838 were nonzero**. Across the latter, **1,026,952,229 Laurent coefficients were positive; none were negative**.

I solved for \(J_{(a,b,c)}\) in increasing order of \(c\), using (3.12) and vertical-strip Littlewood–Richardson multiplication for \(J_{(a,b)}J_{(c)}\). The Pieri division was performed before setting \(t=q^{-d}\). This mattered: at \(n=20\) alone, **34,199 nonzero results** had a vanishing specialized pivot. The recurrence also matched 1,434 Schur coordinates through \(n=10\) against the defining inner product (2.1) at an injective exact evaluation.

One reproducible benchmark, with \([r]=1+q+\cdots+q^{r-1}\), is
\[
[s_{(3,3,2,2,1,1,1)}]\,
\frac{J_{(7,4,2)}(x;q,q^{-1})}{(q-1)^{13}}
=q^{-13}[2]^4[3]^3[4]^2[5].
\]
The counterexample hypothesis is ruled out in the searched range, including every third part \(c=1,\ldots,6\) that occurs there. This favors Wilson’s conjecture but does not prove it.
