[
  {
    "id": "H1",
    "idea": "Test distributed circuit-hyperplane tightenings on the rank-7 polar core at q=25. Label the n new points 0,…,n−1 and tighten the first k seven-subsets in lexicographic order whose sum is 0 modulo n.",
    "why": "The evidence still favors the conjecture, but the polar and Eulerian gamma cubics lack a common separator between their two leftmost roots. Unlike enlarging one hyperplane, this construction subtracts k copies of the Eulerian cubic. The question is whether a collision occurs before the packing limit.",
    "compute": "For n≥9 the zero-sum class has exactly K(n)=binom(n−1,6)/7+(6/7)·1_{7 divides n}, by the roots-of-unity filter. No two members share six points, so every integer k≤K(n) with k≥0 is realizable: truncate the direct sum of Q₇(25) and the specified rank-7 sparse paving block to rank 7. Interpolate the untightened gamma cubic G_n from product-flat counts at n=0,…,6. Form D(n,k)=disc_t(G_n−k(1+114t+720t²+272t³)). For each of the two formulas for K, locate possible negative regions using D(n,0), D(n,K), and the resultant of D with its k-derivative; isolate the quartic's roots at candidate integer n.",
    "progress_signal": "An integer pair with 0≤k≤K(n) and D(n,k)<0 gives a witness once H* is independently computed by Theorem 4.1 and its square-free Sturm count is recorded. Strict positivity throughout the two feasible strips would exclude this construction for every n at q=25, not just sampled sizes."
  },
  {
    "id": "H2",
    "idea": "Glue three projective planes PG(2,q₁), PG(2,q₂), PG(2,q₃) at a single point p by matroid parallel connection, then delete p. The orders can be prime powers of different characteristics.",
    "why": "The deleted point still couples all three planes: once one block spans p, a point in another block closes up to its entire line through p, minus p. Unequal plane orders change the multiplicities of flags before and after that transition at different rates. The result has rank 7 without truncation.",
    "compute": "Use exactly 53 flat types. If p is not spanned, each block is empty, a point, or a line avoiding p (27 types). If p is spanned, each block is empty, a line through p minus p, or the plane minus p, excluding the all-empty choice (26 types). For each fixed upper flat, multiply the three local containment counts to obtain flag counts and the cubic G by Theorem 4.9. Compute its discriminant symbolically; first test sorted triples from {2,3,4,5,8,9,16,25,64,125}, then substitute q₁=2+u, q₂=q₁+v, q₃=q₂+w.",
    "progress_signal": "A negative discriminant at actual prime powers, confirmed by a Möbius computation of H*, certifies a counterexample. Conversely, nonnegative coefficients and a positive constant in the shifted discriminant would exclude all triples at once. A negative value only at non-prime-power orders is not a witness."
  },
  {
    "id": "H3",
    "idea": "Test signed-graph lift matroids of the truncated tetrahedron, using frame matroids of the same signings as controls. Its vertices are (i,j) for distinct i,j in {1,2,3,4}; join vertices with the same first coordinate into triangles and add the six edges (i,j)—(j,i).",
    "why": "Make all four disjoint triangles negative. Their twelve edges are then a basis in the frame matroid but a rank-9 flat in the lift matroid: the frame rank counts each unbalanced component, whereas the lift rank counts only the first. This changes flags at several ranks while preserving ranks on every connected edge set. Both matroids have rank 12, so the test reaches a gamma quintic.",
    "compute": "Switch a fixed spanning tree positive and enumerate the eight remaining signings satisfying the four triangle constraints. For each edge uv of sign s, use the rational column e_u−s·e_v for the frame control; for the lift use the binary incidence column with an extra coordinate 1_{s=−1}. Enumerate flats on the 18 edges. Compute G along covers labelled min(F′ minus F), counting chains by number of ascents while forbidding consecutive ascents and a final ascent, as in Theorem 4.9. Use square-free Sturm counts, not the quintic discriminant sign alone.",
    "progress_signal": "Fewer distinct real roots than the square-free degree flags a hit. Report the signing, exact H* independently rebuilt by Propositions 4.6–4.7, and its Sturm variations at −∞, 0, and +∞. Full negative-root counts for all eight lift cases and their controls would instead exclude this four-triangle construction."
  }
]
