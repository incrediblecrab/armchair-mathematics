I know of no pre-May-2026 counterexample. The literature gives a direct justification of the H1 construction, an independent rank formula for H2, and an exact way to count the flag incidences in H3. None of these results settles the root question.

**H1 — Erections and hyperplane mergers.** Crapo’s *Erecting Geometries* (1970) gives the relevant criterion; Knuth’s *Random Matroids* (1975) gives a constructive treatment. Apply Crapo’s criterion to the rank-5 truncation of \(Q\). Take as proposed hyperplanes the selected \(H\)’s and every rank-5 \(Q\)-flat not contained in any selected \(H\). They span the truncation and are 4-closed there. Every basis of the truncation belongs to exactly one proposed hyperplane: its \(Q\)-closure has rank 5, and two selected sets intersect in rank at most 4. This proves that the simultaneous mergers give an erection, without assuming that successive single mergers commute. A single merger has a second description: principally truncate \(Q\) on \(H\), then truncate to rank 6 (Brylawski, *Constructions*, 1986, for principal truncation).

There is a compact flag-count check. Write \(f_S(P)\) for the number of flags with rank set \(S\). For a merger leaving blocks \(k,l\) in full, put
\[
P=[\hat0,H]_Q=B_2\times L(U_{2,n_k})\times L(U_{2,n_l}),
\]
where \(B_2\) is the rank-2 Boolean lattice. For \(T\subseteq\{1,2,3,4\}\), the correction is
\[
\Delta f_{T\cup\{5\}}=f_T(P)-f_{T\cup\{5\}}(P).
\]
The first term counts flags ending at the new hyperplane; the second counts those ending at a swallowed hyperplane. In particular, **one new hyperplane replaces \(2+n_k+n_l\) old ones**. Flags avoiding rank 5 do not change. Ehrenborg’s flag quasisymmetric function (1996), multiplicative on Cartesian products, is one way to compute these terms.

For a family-wide separator test, fix rational \(s<0\). Then \(\max_M G_M(s)\) is \(G_{\varnothing}(s)\) plus a **maximum-weight matching** value on \(K_{3,4,6,9}\), with each \(ij\)-edge weighted by \(G_{ij}(s)-G_{\varnothing}(s)\). A matching is exactly a legal choice of point pairs. Thus Edmonds’ weighted matching method (1965) gives an exact shortcut: if the maximum is nonpositive, every quadratic in the family with positive constant and leading coefficients has two negative real roots, counting multiplicity. Failure to find such a common cut would not exclude individual real-rootedness.

**H2 — Higher-rank lifts of gain graphs.** Zaslavsky’s *Biased Graphs* I–II (1989, 1991) supply the gain and balance language. The distinction is important: the ordinary biased-graph lift adds **at most one** to graphic rank; this construction can add two. Zach Walsh’s *A new matroid lift construction and an application to group-labeled graphs* is a higher-rank reference; I am unsure of its publication year.

For an edge set \(X\), let \(k(X)\) count components on all eight vertices, including isolates, and let \(g(C)\) be the binary label sum on a cycle. Projection onto the incidence rows gives the independent rank check
\[
r(X)=8-k(X)+\dim_{\mathbb F_2}\langle g(C): C\text{ is a cycle in }X\rangle.
\]
Only fundamental cycles of a spanning forest of \(X\) are needed. In particular, two triangles of the same nonzero gain contribute one gain dimension, not two, even when they share no edge.

Burnside counting gives **27 circular words for the first histogram and 18 for the second**, before any further matroid-isomorphism reductions. Within either fixed histogram the relabeling stabilizer has order two, so the divisor is \(28\). For the first histogram the count is \((630+7\cdot6+7\cdot12)/28\); for the second it is \((420+7\cdot12)/28\). These give checks on the enumeration independent of any polynomial computation.

**H3 — Free products and affine-cube incidences.** Crapo and Schmitt’s *The Free Product of Matroids* (2005) is the direct source. For factors in the chosen order, write \(r_i=r_{P_i}(X_i)\) and \(R_i=r(P_i)\). Expanding the binary free-product formula gives a nonrecursive check:
\[
r(X)=\min\{r_1+|X_2|+|X_3|,\quad R_1+r_2+|X_3|,\quad R_1+R_2+r_3\}.
\]
Their duality rule \((P\square Q)^*=Q^*\square P^*\) gives another rank check; it does **not** identify the dual Chow polynomials of two orders.

The cube’s 14 affine planes form the Steiner quadruple system \(S(3,4,8)\); the other 56 four-subsets are bases. For a **fixed** upper cube subset of size \(s=5,6,7,8\), the number of planes below it is respectively **1, 3, 7, 14**. This follows by affine transitivity and double counting: the number is \(14\binom4{s-4}/\binom8s\). Subtract it from \(\binom s4\) for the lower bases. These are incidences *per upper representative*, so they can be multiplied directly by the two uniform-block binomial coefficients in the lower-flat recurrence.

For the H2/H3 interlacer check, the common-interlacing criterion used by Marcus, Spielman and Srivastava (*Interlacing Families I*, 2015) distinguishes the two possible conclusions. For equal-degree polynomials with sorted real roots \(\rho_{p,j}\), a common weak interlacer exists exactly when \(\max_p\rho_{p,j}\leq\min_p\rho_{p,j+1}\) for every \(j\); strict gaps admit rational cuts. A failed inequality rules out a **common interlacer**, not real-rootedness of any member. I have no explicit polynomial with a root-count deficit from these sources, so the conjecture may still be true.
