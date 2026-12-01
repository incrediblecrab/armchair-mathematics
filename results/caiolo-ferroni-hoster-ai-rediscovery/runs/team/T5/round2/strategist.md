[
  {
    "id": "H1",
    "idea": "Add freely placed points to a dense projective geometry without changing its rank: take M(r,q,n) with rank function min(r, dim(span X) + |S|) on subsets X of PG(r−1,q) and S of n new points.",
    "why": "At n=0 the gamma zeros have magnitude of order q. At fixed q and large n, flags supported entirely on new points give the same leading terms in n as for a uniform matroid. Varying n tests whether two real zeros collide between these regimes, without using a marked-point gluing.",
    "compute": "Use r=7,8 and q=2,3,4,5,8,16,31,64. Every proper flat has type (j,s), a j-dimensional vector subspace and s new points, with j+s<r. Its multiplicity is Gaussian(r,j;q)·binom(n,s); below a fixed (j,s), type (i,h) has multiplicity Gaussian(j,i;q)·binom(s,h). Apply Propositions 4.6–4.7 to obtain the gamma cubic G(t) symbolically in n. Its coefficients have degree at most r−1, so its discriminant has degree at most 28. Isolate the nonnegative real roots of the discriminant and leading coefficient to test the entire integer n-axis, not just a grid.",
    "progress_signal": "An integer n with cubic discriminant <0 certifies a nonreal pair; report (r,q,n), the discriminant, and the exact H*(x)=(1+x)^(r−1)G(x/(1+x)^2). If no such integer exists, check degree drops and integer discriminant zeros separately to certify every n on each tested slice."
  },
  {
    "id": "H2",
    "idea": "Relax circuit-hyperplanes of a binary spike. Start with the GF(2) columns a_i=e_i and b_i=e_i+1, where 1 is the all-ones vector. Relax the first m transversals with an odd number of b_i, ordered by binary mask.",
    "why": "Every such transversal is a circuit-hyperplane, and every integer 0≤m≤2^(r−1) is realizable. Unlike the paving case, the spike retains four-element circuits on every pair of legs. These change the starting gamma polynomial while each relaxation adds the same Eulerian gamma polynomial; those two polynomials need not have a common interlacer.",
    "compute": "For r=7 through 16 compute the unrelaxed G₀ by flat types: partial transversals of k≤r−2 legs (rank k), unions of j complete legs for 1≤j≤r−2 (rank j+1), and the odd full transversals (rank r−1). Their multiplicities are 2^k·binom(r,k), binom(r,j), and 2^(r−1). In Theorem 4.9 every required flag h-entry includes the coatom rank; replacing one transversal coatom by its r facets therefore adds the corresponding Boolean flag h-entry. Thus G_m=G₀+m·gamma(A_r), where A_r is the Eulerian polynomial. Isolate the discriminant and leading-coefficient zeros in m; Sturm-test one integer per intervening cell and every integer boundary.",
    "progress_signal": "A square-free part of G_m with fewer real roots than its degree gives an explicit relaxed spike; record r, m, the exact H*, and the Sturm variations. A clean sweep certifies all choices of relaxed transversals in those ranks, not merely the chosen mask order, because G_m depends only on m."
  },
  {
    "id": "H3",
    "idea": "Compare cographic matroids of two multigraphs built from K₃,₃: replace three edges by parallel bundles of sizes a,b,c, placing them either on one vertex star or on a perfect matching.",
    "why": "Cographic circuits are minimal cuts. In the star placement the three whole bundles form one circuit; in the matching placement each vertex star sees only one bundle. The two matroids have the same size and rank but different incidences among circuits, making this a controlled test of the flag counts rather than of density alone.",
    "compute": "Test 1≤a≤b≤c≤5. A flat is the complement of a bridgeless edge set, encoded by its nine bundle counts u. Its corank is R(u)=sum(u)−6+components(u), counting isolated vertices. For a fixed u, a smaller bridgeless complement v≤u occurs with multiplicity w=product_e binom(u_e,v_e). Memoize the upper-interval polynomial H_u using H_0=1 and, for u≠0, H_u=(−1)^(R(u)+1)[R(u)] + sum_{0<v<u} w·(−1)^(j+1)[j+1]H_v, where j=R(u)−R(v) and [k]=1+x+⋯+x^(k−1). This follows from Propositions 4.6–4.7. One table of at most 6³·2⁶ states per placement covers the entire sweep.",
    "progress_signal": "At the full bundle vector, compare the degree of the square-free part of H_u with its Sturm count on the real line. A deficit, together with the placement, bundle sizes, exact H_u, and endpoint variations, is a counterexample. If both placements pass throughout, that is further evidence for the conjecture, not a proof."
  }
]
