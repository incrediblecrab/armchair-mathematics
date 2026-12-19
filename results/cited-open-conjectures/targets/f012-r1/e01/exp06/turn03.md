REPORT:

**No counterexample. The swapped-block construction has a trivial summand in every nonzero degree for all its parameters:** every \(r,n\ge1\) for paired hexagon blocks, and every \(n\ge1\) and prime \(p\) for paired triangles, including the ordinary lattice. This rules out the proposed mechanism, not a counterexample to Question 4.36 elsewhere.

The exact character averages gave no hits in 139 ordinary hexagon cases (\(r\le10,\ n\le14\), omitting \(r=n=1\)). For triangles with \(n\le12\), the calculation covered **all primes**: small primes directly, and odd \(p>n\) by nonnegative Newton coefficients of the multiplicity polynomials. For example, at \(n=3,p=5\), the trivial multiplicities in degree order were \((1,23,353,1304,1532,546,65,2)\). The negative individual traces did not indicate missing invariants: the ordinary triangle example at \(n=5,m=3\) had trace \(-8\) on the swap with a complemented 5-cycle, but trivial multiplicity \(466\); the hexagon example at \(r=2,n=1,m=7\) had trace \(-4\) on simultaneous rotations, but trivial multiplicity \(79\).

**Why the result extends beyond the search.** Write \(d=4r+n\), with \(r=1\) for triangles. The staircase triangulation contains the \(G\)-invariant edge
\[
E=[(0,0,\mathbf0),(0,0,\mathbf1)],
\]
where the first two entries are block centers. A maximal path containing \(E\) completes the reverse block first, then traverses the cube, then traverses the forward block. Consequently the link fan of the cone over \(E\) refines the product of the \(2r\) polygon sector fans and the braid fan in \(\mathbb R^n/\mathbb R\mathbf1\). The link is complete because the open edge lies in the interior of \(P\).

This gives an exact nonvanishing certificate. For the polygon \(B\), the sector fan is the normal fan of its polar \(B^\circ\); the braid fan is the normal fan of \(Z=\sum_{i<j}[-(e_i-e_j),e_i-e_j]\). Pull back the support function of \((B^\circ)^{2r}\times Z\) to the link. Its degree-one class \(L\) is \(G\)-invariant: the swap exchanges identical polygon factors and negates the centrally symmetric \(Z\). In the ordinary lattice, with \(D=d-1\), its top intersection is
\[
\int L^D=D!\,\operatorname{area}(B^\circ)^{2r}\,2^{n-1}n^{n-2}>0.
\]
Indeed, fan refinement preserves the top intersection of a pulled-back divisor, so this is the normalized volume of the displayed product. The polar areas are \(9/2\) for the triangle and \(3\) for the hexagon. The zonotope volume factor counts labeled spanning trees, each giving a unimodular root basis; it is \(1\) for \(n=1\). Exact cone computations at \(r=1,n=3\) gave respectively \(174960\) and \(77760\).

Thus \(1,L,\ldots,L^D\) are all nonzero invariants. They give invariants in the actual \(h^*\)-coefficients: the reduced Stanley–Reisner ring of the triangulation surjects equivariantly onto the reduced ring of the link by restriction to the star, so each power has an invariant lift by averaging. The source ring is the \(u=0\) summand in equation (15) of the paper. Enlarging the cube lattice does not change this summand: the triangulation rays \((v,1)\) remain primitive, and their complex linear relations and \(G\)-action are unchanged.

This covers every degree through \(d-1\). In the only remaining degree \(d\), Proposition 2.18 identifies the coefficient with the permutation representation on interior lattice points, which is either zero or contains the trivial representation.
