[
  {
    "id": "H1",
    "idea": "Force a matched pair instead of waiting for one in the binary census. On blocks of sizes 4, 5, 6, take simple rank-3 matroids whose bases are all triples except those specified here. In A, forbid {1,2,3} in each outer block. In B, forbid {1,2,3} and {1,4,5} in the middle block. Labels are local to each block. Let N be the rank-4 truncation of the direct sum and test M=N*.",
    "why": "Both constructions have two 3-point lines and exactly 20 mixed 4-point planes: 11+9 in A versus 2·10 in B. All other mixed planes have three points, with equal counts by pair counting. Thus both size histograms agree, but the unique 6-point plane contains a 3-point line in A and none in B. This isolates the incidence contrast the twists missed.",
    "compute": "Compute both dual rank tables using r_M(X)=|X|−4+r_N(E−X), enumerate flats, and obtain exact H* and gamma polynomials G by Propositions 4.6–4.7. Repeat with one and two common singleton coloop blocks added before truncation; the histogram match persists. The largest table has 2^17 entries.",
    "progress_signal": "A nonzero G_A−G_B proves that the two histograms together do not determine the dual's H*. For a counterexample, retain the block specification and exact H*, and give Sturm variations at both infinities showing fewer real roots than the degree of its square-free part. Losing a common cut alone is not a failure."
  },
  {
    "id": "H2",
    "idea": "Test rank-6 restrictions of the Segre point set: the columns u⊗v for [u] in PG(1,q) and [v] in PG(2,q). Delete unions of bilinear sections uᵀAv=0 rather than whole projective subspaces.",
    "why": "A rank-one form deletes an entire plane of the ruling; a rank-two form cuts every such plane in a line. Combining these changes which lower flats survive inside the remaining planes. Rank six gives a sharp target: for G=a+bt+ct², failure is exactly b²<4ac. The paper's nonmatroid example crosses this boundary by only 7, with (a,b,c)=(4,19,23).",
    "compute": "At q=2 test unions of up to three distinct sections; at q=3 test up to two. Take nonzero 2-by-3 matrices modulo scalars and deduplicate section sets under PGL(2,q)×PGL(3,q). Keep spanning restrictions. Precompute ambient subspaces U and their inclusions: U represents a flat exactly when its retained columns span U. Apply Propositions 4.6–4.7 on these marked subspaces and compute b²−4ac in integers.",
    "progress_signal": "A negative discriminant, together with q, the deletion matrices, and H*=a(1+x)^5+bx(1+x)^3+cx²(1+x), is an exact counterexample certificate. Otherwise report the minimum (b²−4ac)/b² and its deletion matrices; nonnegativity in every orbit excludes the specified search space."
  },
  {
    "id": "H3",
    "idea": "Look for a root collision caused by independently adding generic points to two intersecting lines. Start with the graphic matroid of K5 on vertices 1–5 plus the path 1–6–7–8–2. Write b_ij=e_i−e_j. Adjoin u columns b_12+z_i b_23 and v columns b_12+w_j b_16, with all parameters algebraically independent.",
    "why": "One line lies in the dense clique, while the other crosses from the clique into the path. Their common point couples two different families of interval minors. Unlike a compatible packing, neither multiplicity is bounded. Yet a flag can single out at most one new point on each line before it contains that whole line, so every flag count, and hence G, is affine in each multiplicity separately.",
    "compute": "Compute the four rank-7 gamma cubics at (u,v) in {0,1}² and recover G=A+uB+vC+uvD by differences. No symbolic matrix ranks are needed: adding a generic point p on L gives r(X+p)=min(r(X)+1,r(X∪L)). Form the cubic discriminant in u,v; test the integer grid 0–32 first, then use exact real quantifier elimination on the nonnegative quadrant to locate any remaining negative regions. Check degree drops separately.",
    "progress_signal": "An integer pair in a negative-discriminant region gives a certificate after substituting into G and displaying H*=(1+x)^6G(x/(1+x)^2). A region containing only noninteger points does not count. A nonnegative discriminant throughout the quadrant, with degree drops checked, would instead exclude two unbounded multiplicities and strengthen the current evidence favoring the conjecture."
  }
]
