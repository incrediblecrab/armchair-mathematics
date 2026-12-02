I don’t know of a pre-paper counterexample to either part. The most useful lead is for **the clique minus a matching**: its proposed Ehrhart numerator reduces the interlacing test to a comparison of two classical orthogonal-polynomial families. That gives an independent way to compute an exact certificate, though the reduction itself is not one.

1. **Balanced bipartite graphs — signed compositions and a cross-polytope control.** The classical generating function for one signed integer, marked by absolute value \(z\) and signed value \(w\), gives
   \[
   B_j(s,h)=[z^s w^h]\frac{(1-z^2)^j}{(1-z)(1-zw)^j(1-z/w)^j}.
   \]
   The factor \(1/(1-z)\) matters: it counts the ball, not the sphere. This gives a coefficient-extraction check independent of the proposed recursion. A useful control is \(K_{1,b}\): its \(b\) edge directions form a lattice basis of the coordinate-sum-zero lattice, so its polytope is a unimodular cross-polytope. Its Ehrhart polynomial is \(D_b(s)=\sum_k2^k\binom bk\binom sk\). For the balanced cases, square-free factorization and Sturm’s theorem give a decisive test; reciprocity alone gives symmetry, not the root location.

2. **Clique minus a matching — type \(A\), continuous Hahn, and Meixner–Pollaczek.** The complete graph gives the full type-\(A_d\) root polytope, \(d=N-1\); Conway and Sloane’s work on lattice coordination sequences is a pre-paper source for the binomial-square numerator. Write \(C_d=H_{K_{d+1}}\). Since \(D_m\) has Ehrhart series \((1+t)^m/(1-t)^{m+1}\), the identity \((1+t)^2-(1-t)^2=4t\) turns the proposed numerator into
   \[
   H_{N,r}(s)=C_d(s)-\frac r2\bigl(D_d(s)-D_{d-2}(s)\bigr).
   \]
   In the normalization of Koekoek and Swarttouw’s *The Askey-scheme of hypergeometric orthogonal polynomials and its \(q\)-analogue*, the centered \(C_d\) is the continuous Hahn polynomial with all four parameters \(1/2\), divided by \(d!\); the centered \(D_d\) is the Meixner–Pollaczek polynomial \(P_d^{(1/2)}(y;\pi/2)\). **The sign changes on centering:** writing \(P_j=P_j^{(1/2)}(y;\pi/2)\), the correction subtracted from the centered \(C_d\) is \(r(P_d+P_{d-2})/2\). Thus the classical three-term recurrences can evaluate the proposed Wronskian at rational \(y\) without Ehrhart interpolation. Orthogonality of the individual families does not imply interlacing of their differences.

3. **Several missing cliques — Hall’s theorem and Newton’s inequalities.** In the unit-mass transport problem, a set of positive units from one part \(i\) sees exactly \(T-q_i\) negative units; a set meeting two parts sees all \(T\). Hall’s theorem therefore gives the direct-transport deficiency \(\max(0,\max_i(p_i+q_i-T))\). This supplies a classical justification for the additive loss used by the partition search. There is also a stronger certificate to try on any partition returned by that search: if \(Q(u)=\sum_{j=0}^m c_j u^j\) has only nonpositive roots and positive leading coefficient, Newton’s inequalities require
   \[
   \left(\frac{c_j}{\binom mj}\right)^2
   \ge
   \frac{c_{j-1}c_{j+1}}{\binom m{j-1}\binom m{j+1}}
   \qquad(1\le j<m).
   \]
   One exact violation for a named partition disproves (i), **even if every coefficient is positive**. Unlike coefficient minimization, this test is nonlinear, so it is a check on a candidate partition, not an additive knapsack objective.
