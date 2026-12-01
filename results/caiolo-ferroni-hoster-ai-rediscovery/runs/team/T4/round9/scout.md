I don’t know of a pre-May-2026 result that settles the conjecture, and I have no counterexample to report. The five-brace discriminants favor it in that slice, but they say nothing about the new cubic and quartic cases. The most useful literature leads are **orbit-counted flag incidences for H1, the Crapo–Schmitt free product for H2, and signed-graph rank for H3**. The reductions below are deductions from those tools, not reported computations of the proposed polynomials.

### H1 — Braced rigidity duals

**Laman (1970)** gives the exact independence test for generic plane rigidity: every vertex subset of size \(k\ge2\) must span at most \(2k-3\) selected edges. The pebble-game algorithms of **Jacobs and Hendrickson (1997)** and **Lee and Streinu (2008)** implement sparsity tests without choosing coordinates. In particular, use generic rigidity, not a rigidity matrix evaluated at a special board placement.

There is one scope check on the eight cases: **a triangle is the fifth three-edge graph** up to isolated vertices. The eight-case list is complete if the nine removable braces form \(K_{3,3}\), or if the board otherwise forbids a deleted triangle. The edge count alone does not exclude it.

The proposed contraction has the right rank normalization: \(r_R(E-D)=11\) for every \(|D|\le3\). To see this, repeatedly remove an endpoint of a missing edge until a clique remains. The clique has at least four vertices, and in reverse order each vertex has at least two present neighbors, so it can be added by a rigidity-preserving degree-two extension. Thus \((R\setminus D)^*=R^*/D\) gives an independent rank-table check on the interval computation.

For the compressed computation, enumerate complements of **cyclic sets**, not just cyclic flats: the primal complement need only have no coloops in its restriction. For flat orbits \(\mathcal O,\mathcal P\), store the number of members of \(\mathcal P\) strictly above **one fixed** \(F\in\mathcal O\). Full \(S_7\)-orbit weights work even when \(D\) is fixed: start at \(\operatorname{cl}_{R^*}(D)\), and every upward continuation stays in the interval. Store incidences for rank jumps as well as covers; multiplying cover counts would count unwanted intermediate flags. **Rota’s incidence algebra (1964)** gives the Möbius check; **Björner’s EL-shelling of geometric lattices (1980)** gives a second check on flag \(h\)-numbers by descent sets.

### H2 — Ordered free products of affine geometries

This is exactly the **matroid free product of Crapo and Schmitt (2005)**. Its rank formula gives the strict nullity inequality in the question: at equality, adding a missing left element cannot raise rank, so a flat with proper left part is impossible. The free product exists even when the factors use different characteristics. Its dual reverses factor order, \((A\square B)^*=B^*\square A^*\); this is a check on matroid ranks, not an identification of dual Chow polynomials.

The useful counting property is that affine geometries are **perfect matroid designs**: flat size depends only on rank. For a right subset of type \((s,j)\), the two one-element extension counts are exactly \(c_j-s\) and \(q^{b-1}-c_j\). Iterate these counts and divide by \(m!\) for an unordered \(m\)-element extension. This does **not** require subsets of type \((s,j)\) to form an automorphism orbit.

For a jump to \(A\cup Z\), count rank-\(k\) affine flats \(Z\) containing the right closure. The weight is
\[
{b-j\brack k-j}_q\quad(j\ge1),\qquad
q^{b-k}{b-1\brack k-1}_q\quad(j=0,\ k\ge1).
\]
There is one empty flat for \(j=k=0\). The empty-closure distinction matters: using the linear Gaussian count there would already give the wrong number of affine points. The same formulas with \(a,p\) count left-flat incidences.

**The proposed infinite slice is amenable to an exact symbolic test.** Below the whole left side, \(s-j<a-i\), hence \(s\le a+b-i-1\), independently of \(q\). At fixed \(a,b,p\), the recurrence therefore has bounded size and uses polynomials in \(q\) and constant factorial denominators. For \((a,b,p)=(3,3,2)\), one can form the discriminant in \(\mathbb Q[q]\) directly rather than interpolate sampled values. Positive coefficients after shifting \(q=2+x\) would suffice for strict positivity; otherwise Sturm isolation and sign evaluation on \([2,\infty)\) give an exact test.

### H3 — Projective-plane boundary matroids

**Kalai (1983)** is a classical source for torsion in simplicial spanning trees; **Duval, Klivans and Martin (2009)** develop simplicial matrix-tree theorems. Those results explain why the field can matter, but tree totals do not determine flag counts. For these particular matrices, **Zaslavsky’s signed graphs (1982)** give a more direct computational tool.

Delete the rows for the star edges \(7i\). Projection onto the remaining edge coordinates is injective on the cycle space: a cycle supported on a tree is zero. Each cone column \(7ij\) now becomes a signed unit vector at \(ij\). Write \(C=T\setminus U\), let \(W\subseteq U\) be selected facets, and let \(H\subseteq J\) be selected cone edges. The exact contracted rank is
\[
r(W\cup 7H)=|H|+
\operatorname{rank}_{\mathbb F}\partial_{E(K_6)\setminus H,\ C\cup W}-6.
\]
The six contracted columns are independent in both fields. Over \(\mathbb Q\) all ten facets are independent; over \(\mathbb F_2\) their only relation is the sum of all ten, since each edge has two incident facets and the facet adjacency graph is connected.

This formula gives an **independent graph-only rank check**. Regard facets as vertices and each retained edge row as a signed adjacency constraint between its two incident facets. A kernel vector is zero outside \(C\cup W\); along a retained edge its endpoint values agree up to the prescribed sign. A component contributes one kernel dimension exactly when it lies wholly in \(C\cup W\) and its signs are consistent around every cycle. In characteristic two the sign condition disappears. In particular, **every odd characteristic gives the same ranks as \(\mathbb Q\)** for this family.

The proposed \(125\) switch also has a short exact witness. The binary edge cochain supported on \(\{25,26,34,36,45\}\) pairs to zero with every facet of \(T\), but to one with \(\partial125\). Over \(\mathbb Q\), the ten independent facet boundaries span the ten-dimensional cycle space of \(K_6\), so they do span \(\partial125\). This certifies the switch, not a root failure; graphs sharing the switch value should not be merged without an incidence or isomorphism argument.

For all three searches, the final certificate can be short: publish the explicit matroid and exact \(H^*(t)\), divide by \(\gcd(H^*,(H^*)')\), and give the Sturm variations at \(-\infty,+\infty\). A deficit against the **square-free degree** proves a nonreal pair. For passing cases with nonzero constant term, variations at \(-\infty,0\) instead certify that every distinct root is negative.
