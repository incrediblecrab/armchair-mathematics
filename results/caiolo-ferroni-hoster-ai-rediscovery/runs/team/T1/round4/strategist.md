[
  {
    "id": "H1",
    "idea": "Relax transversal circuit-hyperplanes in a nonpaving spike. Over F_p take t=(1,...,1) and columns t and e_i+a t for 1≤i≤r, a∈F_p. A transversal with parameters (a_1,...,a_r) is a circuit-hyperplane exactly when Σa_i=−1. Relax the lexicographically first b of these, for 0≤b≤p^(r−1).",
    "why": "The dense lines through t stay fixed while b varies. Each relaxation replaces one hyperplane by its r facets; flag inversion in Theorem 4.9 gives exactly the Boolean increment A_r(x), the Eulerian polynomial. Thus H*_b=H*_0+b A_r. Even two real-rooted endpoints need not protect the integer parameters between them.",
    "compute": "Start with r=7,...,13 and p=2,3,5. Compute H*_0 by Propositions 4.6–4.7: projection modulo t gives U_(r−1,r), and over each rank-j flat there is one flat containing t and p^j graph sections avoiding t. Write H*_b=(1+x)^(r−1)G_b(x/(1+x)^2). First seek common alternating rational cuts for G_0 and G_(p^(r−1)). If those fail, isolate the discriminant and degree-change parameters of the gamma pencil in b; Sturm-test one integer per intervening interval and each integral boundary.",
    "progress_signal": "Common endpoint cuts certify the entire relaxation interval by affinity, extending the evidence that favors the conjecture. A hit requires r,p,b, the exact expanded H*_b, and a Sturm count showing fewer distinct real roots than the degree of its square-free part."
  },
  {
    "id": "H2",
    "idea": "Amplify the Pappus incidence into intersecting rank-4 flats of a rank-6 matroid. Take the simple rank-3 matroid N with triple lines 123,456,157,247,168,348,269,359, with or without the ninth line 789; all remaining lines are pairs. Replace each point by a block of clones. A set is independent if it splits into two sets, each projecting injectively to an independent set of N.",
    "why": "This is a matroid union. With at least two clones per point, each point block has rank 2 and each triple line spans rank 4. Adding the Pappus incidence therefore changes flags through a proper rank-4 flat meeting six other rank-4 flats in rank 2. It is not a rank-6 paving merger. Unequal block sizes control how much those flags contribute to the quadratic gamma discriminant.",
    "compute": "Give points 123,456,789 block sizes a,b,c respectively, all at least 2. Enumerate flat types using only empty, singleton, or full for each block, weighting singleton choices by the block size. Compute G=g0+g1 z+g2 z² by Theorem 4.9 for both choices of N. Each flag uses at most one singleton choice per block, so each coefficient has degree at most 3 in each of a,b,c. The 64 triples in {2,3,4,5}³ therefore recover G exactly by interpolation. Search Δ=g1²−4g0g2 for a negative value on integer triples.",
    "progress_signal": "An explicit integer triple with Δ<0 gives a nonreal gamma pair; report the corresponding H* and independently recompute it by flat recursion. Conversely, nonnegative coefficients of Δ(2+A,2+B,2+C) would certify all block sizes for that incidence choice, not just the interpolation grid."
  },
  {
    "id": "H3",
    "idea": "Switch two overlapping dependencies independently in a rational planar rigidity matroid. Use the union of K_{ {1,2,3},{4,5,6} } and K_{ {1,4,5},{2,3,7} }, plus any subset of edges 23,45,67. Set p_i=(i,i²), then lower the second coordinates of p_6 and p_7 independently by 0 or 1. The column for ij has p_i−p_j in vertex block i, its negative in block j, and zeros elsewhere.",
    "why": "On the parabola each displayed K_{3,3} has a linear dependency among its nine columns. Moving vertex 6 or 7 off the conic breaks the corresponding dependency without changing the other six-point configuration. The two edge supports share four edges, so switching both can change intermediate flats differently from the sum of the two single switches.",
    "compute": "There are 32 cases and at most 17 columns. Cache one exact subset-rank table per placement, verify the two K_{3,3} ranks at each switch, and reuse the table for all eight brace sets. Compute H* by Propositions 4.6–4.7 and Sturm-test its square-free part. For each brace set of constant total rank across placements, also compute the mixed difference G_11−G_10−G_01+G_00.",
    "progress_signal": "A nonzero mixed difference identifies a brace set where the two dependencies affect the gamma coefficients nonadditively; it is not itself a counterexample. A counterexample requires the brace set and placement, exact H* confirmed from flags, and a Sturm count certifying a nonreal pair."
  }
]
