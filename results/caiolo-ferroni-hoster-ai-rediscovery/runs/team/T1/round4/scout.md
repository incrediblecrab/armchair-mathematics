I know of **no pre-May 2026 counterexample**. The most useful leads are Zaslavsky’s complete lift matroids for H1, Edmonds’ union rank formula for H2, and the Bolker–Roth conic criterion for H3. They give independent checks on all three constructions, but none implies real-rootedness of the dual Chow polynomial. The conjecture may be true.

**H1 — Model every relaxation as a biased graph.** Zaslavsky’s *Biased graphs. II. The three matroids* (1991) gives a model for the whole family, not just its representable starting point. Take an \(r\)-cycle, replace each edge by \(p\) parallel edges, and use the extra element of the complete lift matroid as the tip. Indeed, modulo \(t\), the \(e_i\) represent an oriented cycle with relation \(\sum_i\bar e_i=0\). Choosing a linear functional \(h\) with \(h(t)=1\) gives the edge indexed by \((i,a)\) additive gain \(h(e_i)+a\). A transversal is balanced precisely when its gain sum \(1+\sum_i a_i\) vanishes. For \(p=2\), the starting matroid is the usual tipped binary spike.

No digon is balanced, and two balanced transversals cannot differ on just one leg. Thus **each theta contains at most one balanced cycle**. Deleting any chosen transversals from the balanced-cycle list preserves the biased-graph axiom. In the complete lift matroid, each deleted transversal becomes a basis, with no other basis change. This realizes even the lexicographic intermediate cases without assuming they remain field-representable.

There is also a small independent check on the claimed increment: compute the dual Chow difference for
\[
U_{r,r+1}\quad\text{minus}\quad U_{r-1,r}\oplus U_{1,1}.
\]
The former is a single circuit-hyperplane relaxation of the latter. The changed flags are local to the removed hyperplane and its replacements, so this pair must give the same increment as one spike relaxation. For the pencil, the common-interlacing criterion used by Marcus, Spielman and Srivastava (2015) is directly applicable to equal-degree endpoint gamma polynomials with positive leading coefficients. Common negative separating cuts then certify **every** intermediate parameter. Failure to find cuts is not a counterexample.

**H2 — Reduce the Pappus switch to one term in a rank minimum.** The nine-line and eight-line inputs are the classical Pappus and non-Pappus matroids; removing \(789\) relaxes a circuit-hyperplane in rank three (see Oxley, *Matroid Theory*, 2nd ed., 2011). Use Edmonds’ matroid partition theorem (1965) on two copies of the parallel extension. Writing \(E_I\) for the union of blocks indexed by \(I\), the union rank is exactly
\[
r_U(S)=\min_{I\subseteq[9]}\bigl(2r_N(I)+|S\setminus E_I|\bigr).
\]
In the union-rank minimum, once a block is used, including all its available elements costs no additional input rank. This explains the reduction to point subsets; no representation of non-Pappus is necessary.

The two input rank functions differ **only at \(I=\{7,8,9\}\)**. Consequently the two amplified rank oracles satisfy the exact cross-check
\[
r_{\rm Pap}(S)=\min\!\left(r_{\rm nonPap}(S),\;4+|S\setminus E_{\{7,8,9\}}|\right).
\]
With two clones per point this is also the natural-matroid construction for the integer polymatroid \(2r_N\), in the tradition of Helgason (1974). Extra clones are free additions on the corresponding rank-two flat, **not** parallel additions in the output. Any two span their block, so a flag can distinguish at most one singleton per block. This justifies the proposed tridegree bound and the \(4^3\) interpolation grid for each \(g_i\). A nonnegative shifted-coefficient expansion of \(\Delta\) would rule out a nonreal *gamma pair* throughout the family; to certify the conjectured zero location, also check that the real gamma roots are nonpositive, including degree-drop cases.

**H3 — The two rank switches have an exact six-point certificate.** Bolker and Roth (1980), *When is a bipartite graph a rigid framework?*, and Whiteley (1984), *Infinitesimal motions of a bipartite framework*, are the relevant specialized-placement literature. For planar \(K_{3,3}\) with each vertex triple affinely independent, a nonzero self-stress exists exactly when the six points lie on a conic. Laman’s theorem (1970) concerns **generic** rigidity and cannot certify these placements.

Use the six evaluation rows \((1,x,y,x^2,xy,y^2)\). The five shared vertices determine the unique conic \(y=x^2\): restriction to the parabola gives all univariate polynomials through degree four, and evaluation at five distinct abscissae has rank five. The sixth vertex lies on that conic before its move and off it afterward. Thus each displayed \(K_{3,3}\) has column rank **8 before its own switch and 9 after**, independently of the other switch. On the conic the stress space is only one-dimensional: at each vertex any two incident directions are independent, so one edge stress determines the others by equilibrium. This supplies an exact check on the subset-rank tables before any flag enumeration. Bareiss’ fraction-free elimination (1968) is suitable for the remaining rational rank calculations.

I do not know a published dual Chow computation for any of these particular families. Neither the rigidity rank switches nor a nonzero mixed gamma difference is evidence of a nonreal zero on its own; that requires the exact polynomial and root certificate specified in the question.
