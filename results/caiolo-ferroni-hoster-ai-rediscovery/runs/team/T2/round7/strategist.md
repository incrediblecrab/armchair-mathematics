[
  {
    "id": "H1",
    "idea": "Test the proposed asymmetric binary rank-7 seed with switches that complete two intersecting triangles on demand.",
    "why": "Fix w=e1+e3. For i=5,6,7, the two switches a_i=e3+e_i and b_i=e1+e_i satisfy a_i+b_i=w. Two completed pairs give a flag from one triangle into a rank-3 flat containing both. Switching on e5+e6 adds another point to that same flat when pairs 5 and 6 are complete. This tests an interaction a single flag can actually see.",
    "compute": "Over F2 take the seven basis columns, all nonzero vectors in span(e1,e2,e4), e2+e3, and w, removing duplicates. Toggle the six a_i,b_i and the two columns e5+e6, e4+e6+e7 independently: 256 masks, starting with the 40 having at least two complete pairs. For each mask E, retain precisely the ambient subspaces V with span(E∩V)=V. Compute g from their flag counts. Screen cubics with the log's L test; use the exact discriminant on failures and square-free Sturm for degree drops or ties.",
    "progress_signal": "A negative cubic discriminant is decisive: retain the mask, expand H*=(1+x)^6 g(x/(1+x)^2), and verify it by subflat recursion. If all 256 pass, report whether the same two rational cuts work throughout; a nonzero mixed switch difference alone is not a root failure."
  },
  {
    "id": "H2",
    "idea": "Take duals of rank-4 extensions of M(K5) that force characteristics 2 and 3 in the same matroid, then add a point incident with both parts.",
    "why": "Let H_ij be the graphic hyperplane of edges internal to the split {i,j} versus its complement. In standard edge coordinates it has equation x_i+x_j=0 inside Σx_i=0. A nonzero point p on all four H_1j forces characteristic 3. A simple new point q on H_23,H_24,H_34 forces characteristic 2: otherwise it is parallel to edge 15. These incidences coexist as abstract modular-cut extensions. A third point can change the intersection rank of a p-hyperplane and a q-hyperplane, rather than merely repeating a field-change increment.",
    "compute": "Adjoin p by the modular cut consisting of its four listed hyperplanes and the top, then q by its three listed hyperplanes and the top. Each list has pairwise rank-1 intersections, and q's hyperplanes are unchanged by p. For every hyperplane pair A,B with p in A only, q in B only, and rank(A∩B)≤1, adjoin s by the cut {A,B,top}. For each extension by e with cut C use r(X∪{e})=r(X)+1[cl(X) not in C]. Dualize via r_D(X)=|X|−4+r(E−X). Each final example has 13 elements, rank 9, and only 8192 subset ranks to tabulate.",
    "progress_signal": "Compute the gamma quartic from dual flats. A square-free Sturm count on (−∞,0) below the square-free degree certifies a counterexample; record A,B, the expanded H*, and the Sturm variations. Otherwise, common rational cuts across all mixed pairs would show that even these incompatible incidence requirements preserve root separation in this family."
  },
  {
    "id": "H3",
    "idea": "Test an unbounded family of rank-11 laminar matroids in which a flag can saturate two independently truncated branches in either order.",
    "why": "Use five disjoint uniform leaves U(a_i,n_i) with a=(2,3,3,4,3). Truncate the sum of leaves 1,2 to rank 4 and the sum of leaves 3,4 to rank 5. Take their direct sum with leaf 5 and truncate to rank 11. The two full branches together have rank 9, still below the top. Thus flags can record both saturation events, while the five leaf sizes independently weight competing flag types.",
    "compute": "Group flats by leaf sizes, distinguishing a proper subset from a whole leaf. At each truncation retain proper types below its cap and one full type; count subflats by binomial coefficients. Compute g by Propositions 4.6–4.7. Every flag selects at most a_i−1 named elements of leaf i before taking it whole, so each gamma coefficient has degree at most a_i−1 in n_i. Exactly 216 evaluations at n_i=a_i,...,2a_i−1 recover the full expansion in products of binom(n_i−a_i,d_i). Isolate the roots of its coefficient polynomials to search for four common negative cuts. If none work, Sturm-test actual sizes with n_i−a_i independently in {0,1,4,16,64}.",
    "progress_signal": "A Sturm deficit at integer sizes gives an explicit matroid; expand H*=(1+x)^10 g(x/(1+x)^2) and verify it by flags. Conversely, alternating weak signs on every binomial-basis row, strict on the base row, with the analogous positive constant and quintic-coefficient checks, certify five negative gamma roots for every size vector. That would strengthen the existing evidence for the conjecture without proving it."
  }
]
