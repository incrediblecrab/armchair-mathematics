I know of no pre-May-2026 counterexample or theorem that settles the conjecture. One proposed test can be sharpened immediately: **the cut \(-1/5\) in H1 fails already for \(U_{7,7}\)**. That rules out the cut, not the conjecture.

**H1 — Mixed-size paving.** The relevant construction is a *generalized partition* in the sense of Hartmanis (1959): every 6-subset belongs to exactly one block. Thus any proposed collection of proper blocks of size at least 7 with pairwise intersections at most 5 can be completed by taking the uncovered 6-subsets as blocks. The result is the hyperplane set of a rank-7 paving matroid. This gives a realization test, not just a packing bound. In the reverse direction, *stressed-hyperplane relaxation* is the operation studied by Ferroni, Nasr and Vecchi: relaxing a large paving hyperplane makes all its 7-subsets bases. Their operation is relevant here; I would not import a Kazhdan–Lusztig polynomial formula from that work as a dual Chow formula.

For the cut search, the Boolean lattice is self-dual, so \(U_{7,7}\) gives the classical Eulerian polynomial \(A_7\). Its gamma polynomial, in the Foata–Schützenberger convention, is
\[
G_7(t)=1+114t+720t^2+272t^3.
\]
Thus \(G_7(-1)=335\), \(G_7(-1/5)=603/125>0\), and \(G_7(-1/10)=-434/125<0\). The pair \((-1,-1/10)\) passes this first test; I do not know that it passes the differences. Those tests need only **degree five** in \(m\): write \(G_m(t)=\sum_{j=0}^6 a_j(t)\binom mj\), grouping uniform flag counts by the size of the largest proper flat. Then
\[
\frac{mD_m(t)}{\binom m6}=\sum_{j=0}^{5}(j-6)a_j(t)\binom mj.
\]
The top term cancels before root isolation. Chudnovsky and Seymour (2007) on compatible polynomials and common interleavers is the relevant prior art for passing from generators to nonnegative combinations.

**H2 — A field-sensitive simplicial matroid.** Kalai’s *Enumeration of \(\mathbb Q\)-acyclic simplicial complexes* (1983) and Duval, Klivans and Martin’s *Simplicial matrix-tree theorems* (2009) are useful sources on the role of integral torsion in simplicial boundary matrices. For any column subset, the rational rank minus the binary rank is exactly the number of **even nonzero Smith invariant factors** of its integral boundary matrix. This provides an independent audit of any subset where the two flat computations diverge.

For the specified facets, there is also a short **rank-13 certificate for every attachment**. The projective plane has boundary rank 10 over \(\mathbb Q\) and 9 over \(\mathbb F_2\), by its second homology. Over \(\mathbb F_2\), the edge cochain supported on \(25,26,34,36,45\) evaluates to zero on every listed facet boundary and to one on every missing triangle boundary. Thus *any* of the ten choices raises the binary rank to 10. Both fields now span the cycle space of \(K_6\). Projecting the four mandatory cone boundaries onto the four spoke rows gives the incidence matrix of the connected 4-cycle, of rank 3 over either field. The enlarged graph has cycle-space dimension \(19-7+1=13\), so the optional chords cannot raise the rank further. This controls total rank without assuming the two matroids have the same flats.

**H3 — Intermediate arrangements.** The search term is the Orlik–Solomon *intermediate arrangement* \(\mathcal A_n^k(m)\); Orlik and Terao’s *Arrangements of Hyperplanes* (1992) is a standard reference. The endpoints are the reflection arrangements of \(G(m,m,n)\) and \(G(m,1,n)\); the intermediate members need not themselves be reflection arrangements. Dowling’s group-partition lattices (1973) give the full-coordinate endpoint, and Zaslavsky’s biased-graph/frame-matroid treatment gives the gain-graph description with coordinate marks.

A useful independent check on the grouped contractions comes from Athanasiadis’s finite-field method (1996). For suitable \(q\equiv1\pmod m\), a point in the complement has either no zero coordinate or exactly one zero at an unmarked index; its nonzero coordinates occupy distinct orbits under the \(m\)-th roots of unity. Hence
\[
\chi_{n,k}(q)=
\prod_{i=0}^{n-2}(q-1-im)\,
\bigl(q-(n-1)(m-1)-k\bigr).
\]
More discriminating than checking the total number of flats is the identity
\[
\sum_{b,j}N(b,j)\,\chi_{b,j}(q)=q^n,
\qquad \chi_{0,0}=1,
\]
including the ambient flat in the sum. It partitions points by the smallest flat containing them and tests the **mark counts of the restrictions**, not just their dimensions, before those counts enter the dual Chow recurrence.
