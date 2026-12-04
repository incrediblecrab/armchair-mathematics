REPORT:

**No counterexample exists in this family.** For every \(q\ge4\), adding a bridge or deleting another matched edge in each lobe strictly increases \(R-\lambda_2-1\). The unique minimum at fixed \(q\) is therefore the single bridge with no deletions. This excludes the proposed family, not the unrestricted conjecture.

For an exact three-degree example, take two copies of \(K_5\) labeled \(1,\ldots,5\), delete edge \(12\) in each, and join corresponding vertices \(3\) and \(4\) across the lobes. Direct edge counting and the spectral calculation below give
\[
R=\frac45+\frac8{\sqrt{15}}+\frac2{\sqrt3}+\frac2{\sqrt5},
\qquad \lambda_2+1=2+\sqrt5,
\qquad R-\lambda_2-1>\frac{14}{45}.
\]

**Family certificate.** Put \(w=2k+h\) and \(o=q-w\). On vectors symmetric or antisymmetric under lobe exchange, \(A+I\) acts as \(J-M\pm H\), where \(J\) is all ones, \(M\) is the deleted matching’s adjacency matrix, and \(H\) is diagonal on the bridge endpoints. Since \(M,H\) have disjoint supports, each block is a norm-at-most-one perturbation of \(J\), so each has at most one eigenvalue above \(1\). The Perron mode is symmetric. The antisymmetric quotient on marked and ordinary vertices is \(\left(\begin{smallmatrix}w-1&o\\w&o\end{smallmatrix}\right)\), giving
\[
\delta(w):=q-(\lambda_2+1)
=\frac{q+1-\sqrt{(q+1)^2-4w}}2.
\]
The same formula holds when \(o=0\), since the antisymmetric block then has row sum \(q-1\).

Write \(V=q-R\). Expanding the Randić edge sum gives \(V=\sum_{u<v}(d_u^{-1/2}-d_v^{-1/2})^2\) over all pairs **in one lobe**: deleted pairs and cross edges have equal endpoint degrees. Marking \(t\) previously ordinary vertices per lobe changes at most \(t(q-1)\) pair terms. Each term is bounded by
\[
\left(\frac1{\sqrt{q-2}}-\frac1{\sqrt q}\right)^2
<\frac1{q(q-2)^2}.
\]
Meanwhile \(\delta(w)(q+1-\delta(w))=w\), so increasing \(w\) by \(t\) increases \(\delta\) by at least \(t/(q+1)\). Hence the gap \(\delta-V\) increases by more than
\[
t\left(\frac1{q+1}-\frac{q-1}{q(q-2)^2}\right)
=\frac{t[\,q(q-1)(q-4)+1\,]}{q(q+1)(q-2)^2}>0.
\]

Starting from the zero-gap unmarked pair of cliques gives this lower bound with \(t=w\); the upper bound is \(\delta(w)\le w/q\). Thus the gap is \(w/q+O(w/q^2)\) uniformly, even for linear-size matchings. For \(q<4\), the cases \(k=0\) are covered by the two-clique exclusion, and the only additional tuple \((q,k,h)=(3,1,1)\) has exact gap \(4/\sqrt3-5/3>0\).
