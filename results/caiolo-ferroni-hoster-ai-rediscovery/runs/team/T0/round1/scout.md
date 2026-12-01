I know of no pre-May-2026 result that gives a counterexample or proves the conjecture. The strongest reductions I can justify from the literature are that **H1 can exclude hyperplane profiles without realizing them**, **H2 admits an independent symbolic flag count**, and **H3 needs only 33 cases**. These are reductions, not evidence that any of the tests has passed.

**H1 — Constant-weight codes and paving hyperplanes.** Graham and Sloane’s *Lower Bounds for Constant Weight Codes* (1980) gives the modular-sum construction behind H1: two distinct \(r\)-sets of the same residue cannot share \(r-1\) elements, since exchanging one element changes the sum by a nonzero residue modulo \(n\). The restriction involving \(B\) preserves this property. The standard paving-matroid description by hyperplanes is in Oxley, *Matroid Theory*, 2nd ed. (2011): each \((r-1)\)-set belongs to exactly one hyperplane, with uncovered \((r-1)\)-sets themselves serving as hyperplanes.

There is a useful way to broaden the exclusion test. Write \(u=\binom n{r-1}-\binom h{r-1}-rm\). For a flag containing a hyperplane, let \(k\) be its largest specified rank strictly below the hyperplane, or zero if none is specified. The number of choices of the hyperplane and that \(k\)-flat is
\[
\binom hk+m\binom rk+u\binom{r-1}k.
\]
All lower choices contribute the same Boolean-chain factor. Flags omitting the hyperplane rank are independent of \(m\). Thus the flag calculation is affine in \(m\) and independent of block placement. For **exclusion**, minimize the quadratic discriminant over all integers from \(0\) to \(\left\lfloor(\binom n{r-1}-\binom h{r-1})/r\right\rfloor\), not just up to the modular construction’s prefix limit. A passing test, with the root-sign check below, covers every feasible profile in that range. A failing integer outside the constructed range still needs a realization.

**H2 — Product lattices and truncation.** Direct sum and truncation are standard matroid operations treated by Oxley. Gaussian binomials give a direct flag count against which to check the polynomial recurrence. For specified proper ranks \(d_1<\cdots<d_k<r\), the count is
\[
\sum_{\substack{i_\nu+j_\nu=d_\nu\\
                 (i_\nu,j_\nu)\text{ coordinatewise nondecreasing}}}
\prod_{\nu=1}^{k}
 {i_{\nu+1}\brack i_\nu}_{2}\,
 {j_{\nu+1}\brack j_\nu}_{q},
 \qquad (i_{k+1},j_{k+1})=(a,b).
\]
The endpoint \((a,b)\) counts choices in the ambient spaces; it does **not** contribute the discarded intermediate ranks. The same distinction matters for Möbius inversion: Rota’s product rule (1964) applies between proper flats, but at the truncated top use \(\mu(F,\hat1)=-\sum_{F\le Y<\hat1}\mu(F,Y)\), not the ambient product value. The flag formula is polynomial in \(q\) even though only prime powers realize the geometry. Sturm isolation, as treated in Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed. (2006), can therefore certify whole parameter intervals; zeros of the cubic’s leading coefficient must be specialized separately.

**H3 — Series extensions and Vámos symmetries.** Oxley gives the Vámos matroid and the series/parallel duality used here. The five nonbases distinguish \(A,B\), each occurring three times, from \(C,D\), each occurring twice. One may swap the two elements within any pair, interchange \(A,B\), and interchange \(C,D\). This leaves five unordered placements: within \(A\), within \(C\), across \(AB\), across \(CD\), and across \(AC\). The first four admit an endpoint swap; the mixed \(AC\) placement does not. Thus **\(4\binom{3+1}{2}+3^2=33\)** length assignments suffice. Using only \(s\le t\) in the mixed case would miss cases.

A short check on the occupancy implementation follows from the proposed rank formula: adding an element raises rank automatically unless it completes its class. Consequently \(u\) is a flat exactly when every \(i\) with \(u_i=\ell_i-1\) lies outside \(\operatorname{cl}_V(C)\). For the polynomial certificate, the classical Hermite–Sylvester criterion works even with repeated roots: one negative principal minor of the Newton-sum matrix suffices for failure; for a pass, check positive semidefiniteness, not just nonnegative *leading* minors.

**Certificate caveat for all three tests:** a non-real root of \(G\) certifies failure, but all-real roots of \(G\) alone do not certify success. A positive root \(t>1/4\) also lifts to non-real roots of \(H^*\). For an exclusion, verify that the roots of \(G\) are nonpositive; once reality is established, nonnegative coefficients and a nonzero polynomial suffice. Each negative \(t\) then lifts to two negative reciprocal roots via \(t(1+x)^2=x\).
