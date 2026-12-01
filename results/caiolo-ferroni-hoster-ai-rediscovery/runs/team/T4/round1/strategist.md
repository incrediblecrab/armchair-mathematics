[
  {
    "id": "H1",
    "idea": "Search paving matroids with one large hyperplane and a tunable number of circuit-hyperplanes. This changes two kinds of flag counts while keeping the search one-dimensional.",
    "why": "Write H*(x)=(1+x)^(r-1)G(x/(1+x)^2). Gamma positivity rules out positive zeros, and H* is real-rooted exactly when G is. The paper's rank-6 nonmatroid example has G(t)=4+19t+23t^2, with discriminant -7. This gives a precise inequality to target in actual matroids.",
    "compute": "For 5<=r<=8, r+2<=n<=30 and r<=h<n, take B={0,...,h-1} in Z/n. Select the first k lexicographic r-sets C with sum 0 modulo n and |C intersect B|<=r-2. The bases are the r-sets neither contained in B nor selected. The prescribed blocks intersect pairwise in at most r-2, ensuring basis exchange. The coatoms are B, the k selected sets, and binom(n,r-1)-binom(h,r-1)-r*k ordinary (r-1)-sets. Count flags below each coatom by binomials; flags avoiding coatoms are ordinary subset flags. Apply flag inversion and Theorem 4.9. Every coefficient of G is affine in k, so check discriminant signs over the attainable integer interval rather than constructing each lattice.",
    "progress_signal": "A negative discriminant at an attainable k, together with (r,n,h,k) and the expanded H*, is an exact counterexample. Conversely, testing the discriminant at the actual degree settles this whole parameter box: G is at most quadratic for ranks 5–6 and at most cubic for ranks 7–8."
  },
  {
    "id": "H2",
    "idea": "Glue two finite projective geometries along a shared subspace, then truncate near the top. Test unequal dimensions on the two sides first.",
    "why": "For a single rank-s projective geometry, Theorem 4.1 and Gaussian binomial counts give the coefficientwise limit H*/q^binom(s,2) → (1+x)^(s-1) as q grows. Its zeros therefore approach a multiple root. Gluing and truncation change the mixed flags that determine how those roots separate.",
    "compute": "Over F_q take all projective points in U⊕A or U⊕B inside U⊕A⊕B, with dimensions (c,a,b). Use 1<=c<=3, 1<=a<=b<=5, q in {2,3,5,8,16,64}, and truncation rank R in {c+a+b,c+a+b-1,c+a+b-2} with R>=5. A flat with shared dimension i and projected dimensions j,k has multiplicity [c choose i]_q [a choose j]_q [b choose k]_q q^((c-i)(j+k)). Below it, reuse the same formula with ambient dimensions (i,j,k). Keep types with i+j+k<R and one rank-R top. Compute F* bottom-up by Proposition 4.6 and then H* by Proposition 4.7; no projective points need enumeration.",
    "progress_signal": "Report (q,c,a,b,R), expanded H*, and Sturm variations at minus infinity and 0 for S=G/gcd(G,G'). A variation difference below deg(S) certifies nonreal zeros. If the grid passes, a stronger result is to exclude every prime power for one asymmetric shape by isolating the leading-coefficient and discriminant zeros in q and testing the resulting intervals and exceptional values."
  },
  {
    "id": "H3",
    "idea": "Test series extensions of the dual Vámos matroid, comparing extensions that preserve a four-element circuit with equally large extensions that eliminate every four-element circuit.",
    "why": "In the rank-4 Vámos matroid V, label the pairs A=12, B=34, C=56, D=78. Its only nonbases of size four are the pair unions AB, AC, AD, BC, BD. Inflating one point each from A and B in parallel before dualizing leaves the complement of AB a four-circuit as the dual rank grows. Inflating one each from C and D leaves no four-circuit when both multiplicities exceed one. This tests markedly different short-circuit structure at identical rank and ground-set size, on a nonrepresentable core.",
    "compute": "For every inequivalent pair of distinct points p,s, replace them in V by parallel classes of sizes m_p,m_s from 1 through 6, leave all other m_i=1, and take the matroid dual M. A subset with class counts v_i has rank R(v)=sum(v_i)-4+rank_V({i:v_i<m_i}). Keep v as a flat type exactly when every feasible unit increment raises R. Below a fixed flat v there are product_i binom(v_i,u_i) subflats of each flat type u<=v. Use these multiplicities in Propositions 4.6–4.7 to compute H* exactly. Even at rank 14 there are at most 64*7^2=3136 count vectors.",
    "progress_signal": "For a hit, give p,s,m_p,m_s, the coefficients of H*, and a Sturm count on the square-free part of H* itself. Fewer real roots than its square-free degree is decisive. If every pair orbit and multiplicity passes, that is evidence for the conjecture on this nonrepresentable family, not a proof in general."
  }
]
