[
  {
    "id": "H1",
    "idea": "Test rank-7 matroids with a large flat inside a large hyperplane, rather than several exceptional hyperplanes alone. On disjoint blocks A,B,C, give a subset with block counts (u,v,w) rank min(7, min(6,min(k,u)+v) + min(6,w)). This is a laminar matroid: A has rank k, while A∪B and C are hyperplanes.",
    "why": "The suggested paving search has an exact obstruction. For a paving block of size h, the change in flag counts is that of aug*(L(U_{r-1,h})) minus L(U_{r,h}); 4.9 and 5.4 therefore give correction -G(U_{r,h}). Put C_m=binom(m,r-1). Removing the first permutation entry in 6.10, where a descent at position 1 is forbidden, expresses G(U_{r,m})/C_m in the compatible family p_{r-2,j-1}^{[r-2]} with weights 1-binom(m-j,r-1-j)/C_m for 1≤j<r. These weights increase with m, so packing leaves every corrected weight nonnegative. This excludes paving even in rank 7. The proposed matroid escapes that argument: for k=5, every 6-subset of A lies in A∪B and in every hyperplane A∪{c}, c∈C.",
    "compute": "Take k∈{3,4,5} and block sizes (k+a,6-k+b,6+c) for a,b,c∈{1,3,9,27}. A count vector t represents a flat exactly when incrementing any nonfull coordinate raises its rank. In 4.6–4.7, the number of type-s subflats in a fixed type-t flat is the product of binom(t_i,s_i). Compute the cubic G exactly from H*(x)=(1+x)^6 G(x/(1+x)^2) and take its discriminant.",
    "progress_signal": "A negative discriminant, the block parameters, and the four integer coefficients of G give an explicit witness; check the polynomial independently by 4.9. If none fails, seek two rational points u<v<0 with G(u)>0>G(v) throughout the grid, then prove those signs as functions of the block sizes."
  },
  {
    "id": "H2",
    "idea": "Complete overlapping Fano planes in rank 6. Over F_2 take all six columns e_i, all fifteen e_i+e_j for i<j, and the column e_i+e_j+e_k for each triple ijk of a 3-uniform hypergraph T on six vertices.",
    "why": "Each added column completes a coordinate Fano plane. Two completed planes can share a full line, share just a point, or be disjoint. Thus even at fixed column count, the search varies incidences contributing to the two-isolated-ascent coefficient g2. The paper's nonmatroid example gives a precise target: its G=4+19z+23z² crosses the quadratic threshold by just 4g0g2-g1²=7.",
    "compute": "Run all 2,136 hypergraphs up to permutation of the six coordinates. Precompute the 2,825 subspaces of F_2^6 and their inclusions. For each column set X retain exactly the subspaces W spanned by X∩W; these are its flats. Use 4.6–4.7 to compute G=g0+g1 z+g2 z² and maximize the exact fraction 4g0g2/g1².",
    "progress_signal": "A fraction greater than 1 gives a negative integer discriminant. Report T, H*=(1+x)^5 G(x/(1+x)^2) with its exact coefficients, and that discriminant. Otherwise the exact maximum and an attaining T quantify how close any plane-overlap pattern in this family gets."
  },
  {
    "id": "H3",
    "idea": "Stretch inequivalent elements of the Vámos matroid in series. Start with four disjoint pairs A,B,C,D; the bases are all four-subsets except A∪B, A∪C, A∪D, B∪C, B∪D. Replace each element i by a series class of length l_i.",
    "why": "A forbidden four-set Q becomes a circuit of length sum(l_i for i in Q). Permuting the same lengths can therefore move several circuit defects to different ranks without changing total rank or corank. Comparing such placements tests the effect of where flags encounter dependencies, not high rank alone. Every candidate retains the nonrepresentable Vámos minor.",
    "compute": "Take l_i∈{1,2,3} with 3≤sum(l_i-1)≤7, modulo pair symmetries. For a subset X let J index the series classes wholly contained in X; its rank is |X|-|J|+rk_Vámos(J). Enumerate flat count vectors using this oracle and binomial subflat multiplicities in 4.6–4.7. For each resulting G compute S=G/gcd(G,G') and its exact Sturm variations at minus infinity and zero.",
    "progress_signal": "A negative-root count below deg(S) certifies nonreal zeros: G has nonnegative coefficients and positive constant term. Publish the length vector, exact H* in gamma form, and Sturm variations, then recompute H* from labeled flags. A clean sweep excludes every placement in the stated range and adds to the existing evidence favoring the conjecture, without settling it."
  }
]
