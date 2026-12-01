[
  {
    "id": "H1",
    "idea": "Add m generic points to PG(5,q) minus one point p: take the rank-6 truncation of (PG(5,q) minus p) ⊕ U_{m,m}, for q in {11,31,127}.",
    "why": "At m=0 both gamma roots lie below −2. As m grows, G(t)/binom(m,5) tends to 1+26t+43t², whose two roots lie in (−1,0): only flags using five new points contribute to the leading term, so it is the uniform limit. The roots must change position, but need not collide.",
    "compute": "Proper flats are pairs (F,J) with rk(F)+|J|≤5. For m=0,…,5 count flags using Gaussian flag counts for F (omit p itself, not higher subspaces through p) and binomial counts for nested J. Use Theorem 4.9 to interpolate G=a+bt+ct² coefficientwise in m. Isolate the real roots of D(m)=b²−4ac, of degree at most ten, and test each negative interval for a nonnegative integer.",
    "progress_signal": "For a hit, give q,m, the integer D<0, and H*=a(1+x)^5+bx(1+x)^3+cx²(1+x), independently rebuilt by Theorem 4.1 on flat types. Otherwise this excludes every integer m for all three q, not just the interpolation grid."
  },
  {
    "id": "H2",
    "idea": "Relax parity-selected circuit-hyperplanes in a binary spike. In rank r take the column pairs (e_i,e_i+u) over GF(2), where u is the all-ones vector. Relax the first k odd transversals in lexicographic order; odd means choosing an odd number of second columns.",
    "why": "Each odd transversal is a circuit-hyperplane. Relaxing it preserves the four-element circuits on pairs of legs, so the matroid remains nonpaving. It replaces that hyperplane by its r subsets of size r−1. In Theorem 4.9 the resulting flag-h increment is exactly the Boolean one, giving H*_k=H*_0+kA_r. These realizable integer weights could produce a root collision in gamma degree three or higher.",
    "compute": "For r=7,…,12 compute H*_0 by Propositions 4.6–4.7 grouped by proper flat type: partial transversals of size at most r−2, unions of 1 through r−2 whole pairs, and odd full transversals. For every k=0,…,2^(r−1), convert H*_0+kA_r to G and count the real roots of Q=G/gcd(G,G′) by Sturm.",
    "progress_signal": "A count below deg(Q), together with r,k, the exact H*_k and Sturm endpoint variations, certifies failure. A clean run excludes every choice of odd transversals to relax at those ranks: the polynomial depends only on their number."
  },
  {
    "id": "H3",
    "idea": "Test rank-6 cographic matroids with a three-edge cut separating two cyclic subgraphs. Start with two copies of K_{2,3} joined by a matching between their three degree-two vertices; mark a matching edge.",
    "why": "The separating cut gives a three-point line in the bond matroid. Test whether the correction terms of Theorem 6.6 at a cut edge destroy real-rootedness: if deletion plus contraction gives gamma polynomial a+bt+ct² and the correction is ut+vt², the discriminant changes by exactly 2bu+u²−4av. This identifies which contribution would have to overwhelm the initial margin.",
    "compute": "Enumerate simple 3-edge-connected host graphs on n vertices with n+5 edges, one per isomorphism class. Minimum degree three gives n≤10, hence at most 2^15 edge subsets per graph. A set A is a cographic flat exactly when G−A is bridgeless; its rank is |A|+1−components(G−A), counting isolated vertices. Compute H* from these flats by Propositions 4.6–4.7 and extract u,v at edges of separating three-edge cuts.",
    "progress_signal": "Require the host edge list, exact H*, and a negative final discriminant; a negative change alone is not a counterexample. Otherwise report the exact minimum of b_M²/(4a_M c_M) and its graph over the census. The evidence so far favors the conjecture, without settling it."
  }
]
