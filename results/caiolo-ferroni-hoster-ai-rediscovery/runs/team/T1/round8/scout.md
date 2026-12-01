I know of no pre-May-2026 proof or certified counterexample from memory. Two reductions look especially useful: Crapo’s extension theorem justifies the subset-sum search in H2, and in H3 **every proposed instance has rank ten over both fields**. The field comparison therefore tests a change in dependencies, not a change in degree.

**H1 — Parallel connection, followed by parallel extension.** Start with the parallel connection \(P_p(U_{2,a+1},U_{2,b+1})\) at the common point \(p\), then add \(m-1\) parallel copies of \(p\). This gives exactly the proposed \(N\). Brylawski’s *Modular constructions for combinatorial geometries* (1975) and Oxley’s *Matroid Theory* (2nd ed., 2011) are references for the connection machinery; dualizing turns the parallel extension into a series extension. A rational representation takes \(m\) copies of \((1,0,0)\), the columns \((i,1,0)\) for \(1\le i\le a\), and \((j,0,1)\) for \(1\le j\le b\).

For occupancy \((k,i,j)\) in the parallel class, \(A\), and \(B\), respectively, this gives
\[
r_N(k,i,j)=
\begin{cases}
1+\mathbf1_{i>0}+\mathbf1_{j>0},&k>0,\\
\min\{3,\min(2,i)+\min(2,j)\},&k=0.
\end{cases}
\]
A useful independent flat test is that \(F\) is a flat of \(N^*\) iff \(N|(E\setminus F)\) has **no coloops**. Thus both the rank test and the flat test work on occupancy triples. In the flag recursion, the binomial containment multiplicities are essential: the unweighted poset of triples is not the lattice of flats.

**H2 — Modular cuts and the exact local change.** Crapo’s *Single-element extensions of matroids* (1965) gives the relevant existence theorem. Distinct hyperplanes of \(K\) have join of rank seven, so two rank-six hyperplanes are a modular pair exactly when their meet has rank five. The proposed intersection bound therefore makes the selected hyperplanes together with the top a modular cut. The two seed hyperplanes meet in the three specified elements of \(C\), of rank three. This constructs an abstract matroid extension; no linear representability assumption is needed.

There is a direct flag-level reason the changes add. Write \(e\) for the new point. Relative to the free extension, selecting \(H\) removes the rank-six flats \(H\) and \(F\cup\{e\}\) for each rank-five flat \(F\subset H\), and inserts \(H\cup\{e\}\). All lower-rank flats stay fixed. No removed \(F\cup\{e\}\) is charged to two selected hyperplanes, and no flag contains two rank-six flats. Hence the differences add for **each rank-selected flag count**, before conversion to \(G\). Singleton computations can also be reused: hyperplanes with the same three block occupancies are conjugate under block permutations. For a pack of cubics with positive leading and constant coefficients, common cuts \(q_1<q_2<0\) with \(G(q_1)>0>G(q_2)\) certify three negative roots for every selection; the proposed signed subset-sum minimum tests those strict inequalities exactly.

**H3 — Simplicial boundary matroids and torsion.** Kalai’s *Enumeration of \(\mathbb Q\)-acyclic simplicial complexes* (1983) and Duval, Klivans and Martin’s *Simplicial matrix-tree theorems* (2009) are relevant sources for simplicial spanning trees and torsion. Their tree enumerators are not Chow polynomials. The useful computational link is that for a triangle subset \(S\), with no higher-dimensional faces,
\[
r_{\mathbb F}(S)=|S|-\dim_{\mathbb F}H_2(S;\mathbb F).
\]
Smith normal form of the integer boundary submatrix gives an independent exact check on both field ranks.

For this particular \(T\), the mod-two dependence is the sum of all ten faces of the closed triangulation; over \(\mathbb F_3\) the ten columns are independent. To see what happens on adding triangles, take the mod-two edge cochain that is one on the five pentagon diagonals \(\{i,i+2\}\) and zero elsewhere. It evaluates to zero on every triangle boundary of \(T\) and to one on **every** omitted triangle boundary. Thus the first addition raises binary rank from nine to ten, and all columns lie in the ten-dimensional cycle space of \(K_6\). In every proposed restriction, \(T\) is consequently a **circuit-hyperplane over \(\mathbb F_2\)** and a **basis over \(\mathbb F_3\)**. This identifies one exact change to check; it does not establish that it is the only changed basis.

For certification across all three searches, compare the negative-root Sturm count of \(G_{\rm sf}=G/\gcd(G,G')\) with **\(\deg G_{\rm sf}\)**, not \(\deg G\): repeated negative roots are not failures. With positive constant and nonnegative coefficients, a deficit forces a nonreal root, which also forces a nonreal root of \(H^*\) under the stated substitution. I have no such deficit or exact counterexample to report; these constructions remain consistent with the conjecture.
