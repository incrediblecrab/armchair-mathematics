[
  {
    "id": "H1",
    "idea": "Switch a rank-3 flat between Fano and non-Fano while varying the columns connecting it to the rest of a rank-5 or rank-6 matroid.",
    "why": "The columns e1+e2, e1+e3, e2+e3 have determinant -2 on the first three coordinates: they form a circuit over F2 but are independent over F3. This changes chains below the hyperplanes, exactly where the paving proof uses Boolean intervals.",
    "compute": "For r=5,6 over F2 and F3 take e1,...,er,e1+e2,e1+e3,e2+e3,e1+e2+e3,sum_i e_i. Append each subset of (e1+e4,e2+e5,e3+er,e4+e5,e1+e4+er) in listed order: 128 matrices. Using minimum-new-column labels, group maximal chains by their terminal flats F<H of ranks r-2,r-1. Let q_FH(t) count them by number of ascents, rejecting consecutive ascents and a final ascent. By Theorem 4.9, G=sum q_FH. Write D(a+bt+ct^2)=b^2-4ac. Test D(G), and solve D(q_i+s q_j)<0 for rational s>=0 for pairs of distinct nonzero contributions within each matrix.",
    "progress_signal": "D(G)<0 is a hit: report the field, column mask, exact H*=(1+x)^(r-1)G(x/(1+x)^2), and integer D(G). A nonreal root of G cannot lift to a real x. If only a local combination fails, its two flat pairs and rational s rule out a common interlacer for that decomposition, not the conjecture."
  },
  {
    "id": "H2",
    "idea": "Relax transversal circuit-hyperplanes of tipless binary spikes in ranks 5 through 12.",
    "why": "Unions of two legs remain 4-circuits, so these matroids stay nonpaving. Relaxing a circuit-hyperplane C replaces one coatom by the r sets C minus one element. Flag inclusion-exclusion at rank r-1 then gives the Boolean flag-h increment on every rank set containing r-1. These include all entries used in Theorem 4.9, so each relaxation adds exactly the Eulerian polynomial A_r to H*. This gives an attainable family of sums without assuming a common interlacer.",
    "compute": "Start with F2 columns a_i=e_i and b_i=e_i+u, where u=sum_i e_i is not itself a column. Transversals choosing an odd number of b_i are circuit-hyperplanes; relax the first m in bitmask order, 0<=m<=2^(r-1). Compute H*_0 by Propositions 4.6-4.7: the proper flats are partial transversals on j<=r-2 legs, nonempty unions of j<=r-2 whole legs, and odd transversals, with multiplicities 2^j binom(r,j), binom(r,j), and 2^(r-1), respectively. For every m convert H*_0+m A_r to G_m and Sturm-test Q_m=G_m/gcd(G_m,G'_m).",
    "progress_signal": "A Sturm count on (-infinity,0) below deg Q_m certifies nonreal roots: G_m has nonnegative coefficients and positive constant term. Retain r, m, the exact H*_m, and both endpoint variations. Conversely, an exact common interlacer for G_0 and the gamma polynomial of A_r excludes every relaxation at that rank."
  },
  {
    "id": "H3",
    "idea": "Truncate the direct sum of U_{2,a}, U_{3,b}, and U_{3,c} to rank 6, allowing the three block sizes to grow independently.",
    "why": "Both rank-3 blocks cannot be saturated in a proper flat, but the rank-2 block can be saturated alongside either one. Unequal block sizes therefore reweight distinct flag types. The rank-6 target is concrete: the nonmatroid poset in Remark 7.4 has G=4+19t+23t^2 and misses real-rootedness by D=-7.",
    "compute": "Use block-rank profiles (i,j,k) of sum <6 plus one top. In U_{d,n}, a coordinate h<d is an h-subset and h=d is the whole block, giving binomial subflat counts for Propositions 4.6-4.7. Only the choice of the largest unsaturated subset in each block of a flag depends on its ground-set size. Thus each gamma coefficient has multidegree at most (1,2,2) in (a,b,c); interpolate exactly from the 18 triples in {3,4} x {4,5,6} x {4,5,6}. Form D=gamma1^2-4 gamma0 gamma2. For 4<=b<=c<=128, solve D(a,b,c)<0 over all integers a>=3; it is at most quadratic in a.",
    "progress_signal": "An integer triple with D<0 supplies the matroid; report its exact H* and signed discriminant. In the other direction, nonnegative coefficients of D(3+s,4+v,4+v+w) would, by symmetry in b,c, exclude the entire unbounded family a>=3, b,c>=4. That would strengthen the current evidence favoring the conjecture."
  }
]
