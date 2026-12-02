REPORT:

**Conjecture 4.10(i) is false.** Take \(G=K_{14}\) with a perfect matching removed, the complete multipartite graph of type \((2,2,2,2,2,2,2)\). Set \(F(y)=i^{-13}H_G(-\tfrac12+iy)\). At \(j=20\), hence \(y=5/8\), the exact certificate is
\[
\bigl((F')^2-FF''\bigr)(5/8)
=-\frac{261580133137462635132690875591044651}
        {4577837045102707778415204724623015936}<0.
\]
If all roots \(\rho\) of \(F\) were real, then away from them \((F')^2-FF''=F^2\sum_\rho(y-\rho)^{-2}\ge0\), and the inequality extends to the roots by continuity. Thus \(H_G\) has a root off \(R\). This also rules out the interlacing in (ii) with the prescribed deletion \((2^6,1)\), since Definition 2.2 requires both polynomials to have all roots on \(R\).

**Reconstruction from the lattice definition.** A zero-sum integer vector belongs to \(sP_G\) exactly when its total positive mass \(m\) is at most \(s\) and each part has absolute mass at most \(s\). Necessity holds on every edge vector and hence on the dilated convex hull. For sufficiency, match positive units to negative units across distinct parts. If \(M\) is the largest absolute mass of a part, Hall’s theorem leaves \(\max(0,M-m)\) units unmatched on each side: sources in two distinct parts together see every sink. Routing each unmatched pair in at most two edges uses at most \(\max(m,M)\le s\) edges in total.

For \(a_\pm=\max(\pm a,0)\), form the single-part polynomial
\[
B_s(u,v)=\sum_{|a|+|b|\le s}u^{a_++b_+}v^{a_-+b_-}.
\]
Independently of the recurrence scan, counting \(\sum_{m=0}^s[u^mv^m]B_s(u,v)^7\) for \(s=0,\ldots,13\) gave the degree-13 Ehrhart polynomial
\[
H_G(x)=\sum_{k=0}^{13}
\left[\binom{13}{k}^{\!2}-14\binom{11}{k-1}\right]\binom{x+13-k}{13},
\]
with out-of-range binomial coefficients zero. Rotating and differentiating this polynomial gave the fraction above.

The exact scan found **860 negative values in 19,350 evaluations**. The first failing \(N\) on the grid was \(14\), with negatives at \(j=19,20,21,22\). Negatives also occurred at \(N=16,18,20\) and at every \(N\) from \(22\) through \(160\).
