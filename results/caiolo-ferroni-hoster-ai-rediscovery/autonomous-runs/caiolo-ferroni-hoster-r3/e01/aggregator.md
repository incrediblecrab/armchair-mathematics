[
  {
    "idea": "Search the four-block Vámos expansions, starting at rank 6, then ranks 7 and 8.",
    "why": "These nonrepresentable matroids have independently variable block sizes and one exceptional pair of blocks. The cheapest case needs only 36 evaluations to recover the exact test for every size tuple.",
    "compute": "On blocks A,B,C,D let v be 0 on the empty set, 2 on singletons, 3 on pairs except v(CD)=4, and 4 on larger sets. Use p(S)=v(S)+|S∩{A,B}|, v(S)+min(3,|S|), or 2v(S) for ranks 6, 7, or 8. For sizes n_i≥p({i}), set R(a)=min_S(p(S)+Σ_{i∉S}a_i). Enumerate counts a_i below p({i}) or equal to n_i; retain a if adding a point in each nonfull coordinate separately raises rank. A downward step a→b counts ∏ binom(a_i,b_i) subflats. Here and below, the flag test is: count flags f(T) at proper ranks T, set β(D)=Σ_{T⊆D}(-1)^{|D|-|T|}f(T), and form G(z)=Σ_S β([r−1]∖S)z^{|S|} over S⊆[r−2] without consecutive entries. Theorem 4.9 gives H*(x)=(1+x)^{r−1}G(x/(1+x)²).",
    "progress_signal": "Each flag leaves a full block at most once, so the component degrees of G are at most (2,2,1,1), (2,2,2,2), or (3,3,3,3). Interpolate G, not its discriminant, on 36, 81, or 256 tuples; at rank 8 try the 49-point paired-size grid first. An admissible tuple, its exact G, and a negative quadratic or cubic discriminant certify failure. No failing tuple is supplied."
  },
  {
    "idea": "Decide both one-parameter gain-graph searches: the unmarked six-cycle and two squares sharing an edge with all coordinate hyperplanes present.",
    "why": "These are inexpensive whole-family decisions, not parameter sweeps: six evaluations per graph determine the quadratic gamma polynomial for every gain order.",
    "compute": "Use normals e_i−ω^a e_j for each edge and all powers of a primitive mth root. On the cycle take m≥2; on squares 12341 and 34563 add all e_i and take m≥1. A flat type is a zero set Z and a partition of its complement into connected blocks. On the unmarked cycle every component induced by Z must have at least two vertices; on the marked graph Z is unrestricted. In an upward step every old block must be swallowed by the new zero set or contained in a new block. Its multiplicity is m^{Σ_B(k_B−1)}, where k_B counts old blocks in surviving new block B. Apply the flag test.",
    "progress_signal": "For G=a+bz+cz² each coefficient has degree at most five in m: phase choices along a proper flag cost at most its final rank. Interpolate from six consecutive admissible orders, isolate the real roots of b²−4ac, and check its negative intervals for integers. This gives either an explicit witness or an exclusion for every order on that graph."
  },
  {
    "idea": "Test U(2,m+1) ⊕ PG(6,q), especially along m=q^k.",
    "why": "This rank-9 family has a specific instability to probe: four Chow roots coalesce at −1 in the joint large-parameter limit. It costs only 24 rank-pair states to compute a specialization.",
    "compute": "For 0≤a≤2, 0≤b≤7, compute P_ab=1+Σ [a choose i]_{1/m}[b choose j]_{1/q}(x+⋯+x^{d−1})P_ij over i≤a, j≤b, d=a+b−i−j≥2, using Gaussian binomials. Theorem 4.1 gives H*=m q^21 P_2,7. Extract G from P_2,7=(1+x)^8G(x/(1+x)²). Start with m=q^k for small positive k, then vary m independently near any change in root count.",
    "progress_signal": "The limiting G is 1+13z+15z², of degree two rather than four; the limit itself is not a failure. At an integer m≥2 and prime power q, a Sturm count on (−∞,0) below deg(G/gcd(G,G′)) for the square-free part is an exact certificate. A quartic discriminant sign alone is not a complete test."
  },
  {
    "idea": "Test the rank-6 affine-layer matroids B₄(q,n) for all 2≤n≤q at each prime q.",
    "why": "Changing the number of layers affects a flag multiplicity only once. The result is a quadratic integer minimization in n, even for arbitrarily large q.",
    "compute": "Represent B_j by (1,u,t) with u∈F_q^j and t∈{0,…,n−1}; let A_j denote one layer. Their ranks are j+2 and j+1. For k=j−i and g=[j choose i]_q, downward counts are B_j→A_i: ngq^k, B_j→B_i: gq^{2k}, and A_j→A_i: gq^k. Count proper flags from B₄ and apply the flag test. Each flag switches from B to A at most once, so every coefficient of G=a+bz+cz² is affine in n.",
    "progress_signal": "For each q minimize D=b²−4ac at n=2,q and, only for an interior convex vertex, its neighboring integers. A negative minimum gives the parameter and exact certificate; a nonnegative minimum excludes every allowed layer count at that prime."
  },
  {
    "idea": "Decide the projective cones over the cycle matroid of K₃,₄ for all prime powers q.",
    "why": "One fixed graphic lattice suffices for the entire rank-7 family. The field order changes the counts of flats avoiding the apex but not those containing it.",
    "compute": "With v_e the reduced oriented incidence columns, use the apex (0,1) and columns (v_e,t) for t∈F_q. Enumerate base flats F by graphic closure on the 12 edges. Over F there are two types: a graph of a functional, of rank r(F), and an apex flat, of rank r(F)+1. For F≤J, a fixed graph has q^{r(J)−r(F)} graph extensions over J and one apex extension; an apex flat has just the apex extension. Start at the graph over the empty flat and apply the flag test.",
    "progress_signal": "The gamma coefficients have degree at most six in q, since graph-extension exponents telescope along a flag. Isolate negative intervals of the cubic discriminant, of degree at most 24 in q. Only an interval containing a prime power yields a witness; otherwise the whole family is excluded."
  },
  {
    "idea": "Search two-block truncations: Tr₆(U(3,n) ⊕ PG(3,q)) and Tr₇(U(3,m) ⊕ U(5,n)).",
    "why": "Both have two independent parameters but at most 24 block-rank states. The first contrasts uniform and projective intervals; the second needs just 15 evaluations for its full bivariate gamma polynomial.",
    "compute": "Descend from the untruncated top through the prescribed proper ranks; truncation preserves all of them. Multiply the two block counts on each step. For a projective block the count from i to u is [i choose u]_q. For U(s,N) it is binom(i,u), except that leaving i=s for u<s gives binom(N,u). Apply the flag test. The gamma coefficient bidegrees are at most (2,6) in (n,q) and (2,4) in (m,n), respectively.",
    "progress_signal": "Recover G on a 3×7 or 3×5 grid. At each fixed second parameter, isolate negative intervals of the quadratic or cubic discriminant in the first. Require n≥4 and q a prime power in the first family, or m≥4 and n≥6 in the second."
  },
  {
    "idea": "Search free extensions of PG(6,q) with n new points, concentrating on n near q, q², …, q⁶.",
    "why": "The unextended geometry has six Chow roots approaching −1. These six scales are where successive terms in the constant coefficient compete, giving a reason to search them before an arbitrary grid.",
    "compute": "Use the rank-7 truncation of PG(6,q) plus a free n-set. A proper flat is an old subspace of dimension a and a b-subset of new points, with a+b≤6. Descend from (7,n); the count for (a,b)→(i,j) is [a choose i]_q binom(b,j). Apply the flag test. Each gamma coefficient has degree at most six in n, so seven evaluations recover it for a fixed q. Check the constant coefficient against [t⁶](1+t)^n∏_{k=1}^6(1+q^k t).",
    "progress_signal": "At each prime power q, isolate the negative intervals of the cubic discriminant in n, of degree at most 24. This checks every nonnegative integer n, including those between the suggested scales."
  },
  {
    "idea": "Use one shared-point flat counter for three searches: parallel-connected projective blocks, their truncation, and deletion of the common point.",
    "why": "Containing the shared point changes the number of lifts of each quotient subspace. Truncation and deletion alter different flags, while the largest of the three counters has only 54 types before deletion.",
    "compute": "Test the parallel connection of projective blocks of ranks (3,4) over independent prime powers; the rank-6 truncation of two rank-4 blocks sharing a point over fields of orders 2^a,2^b; and three rank-3 blocks sharing a point over orders 2^{a_i}, with that point deleted. For the latter two, realize the blocks in independent coordinate directions modulo their common line. A type (c,u) records point containment c and quotient dimensions u_i, of total rank c+Σu_i. Its downward count to (b,v)≤(c,u) is ∏[u_i choose v_i]_{q_i}q_i^{(c−b)v_i}. For truncation sample only ranks 1–5; for deletion omit exactly the type (1,0). Apply the flag test.",
    "progress_signal": "Use the quadratic discriminant for the two-block cases and the cubic one for the deletion. Fix all but one field order for exact interval isolation, or substitute q_i=2^{k_i t} to test a whole ray as a univariate polynomial in 2^t. A negative sign must occur at admissible field orders."
  },
  {
    "idea": "Decide PG(2,p) ⊕ PG(3,q) by reducing the two-dimensional search to finitely many strips.",
    "why": "The leading term already favors real roots when both field orders are large. Unlike a bounded grid search, an exact translated-coefficient test can certify where the remaining search ends.",
    "compute": "For permutations of [7] with nonconsecutive ascents and no final ascent, sum p^i q^j z^{number of ascents}, where i,j count inversions within the subwords on {1,2,3} and {4,5,6,7}. Gaussian flag counts and the flag test give this sum as G. Form D=disc_z(G). The coefficient of p³q⁶ in G is 1+11z+12z²+z³, so D has positive corner term 7537p¹²q²⁴ and no exponent exceeding either bound.",
    "progress_signal": "Increase N until D(N+u,N+v) has positive coefficients; the positive corner term guarantees termination. For each prime power below N in either coordinate, isolate the negative intervals in the other and check for prime powers. This decides the family, not just its large diagonal."
  },
  {
    "idea": "Use weak-chain convolution for repeated line blocks, then for repeated truncated branches.",
    "why": "One calculation covers both a variable number of rank-2 blocks and a model with a second layer of dependence. The exceptional line size enters only to low degree.",
    "compute": "First use Tr₇(U(2,3)^{⊕t} ⊕ U(2,n)), t≥3,n≥4. Then use Tr₆(B₃^{⊕m} ⊕ B_q), m≥2,q≥3, where B_s=Tr₄(U(2,s)^{⊕3}). On U(2,s) a valid weak rank chain counts s if it visits rank 1 and one otherwise. Convolve over componentwise rank splits for direct sums; for truncation remove terminal entries equal to the new top rank before looking up the old chain. Apply the flag test to the resulting proper flag counts.",
    "progress_signal": "In the first family G is affine in n, so its cubic discriminant has degree at most four in n. In the second, a proper flag uses at most five ordinary branches and three exceptional lines, so its quadratic discriminant has bidegree at most (10,6) in (m,q). Isolate negative integer ranges in the exceptional size at each fixed repeat count."
  },
  {
    "idea": "Extend the complete-graphic search to M(K_n), starting at n=9 rather than repeating n=8.",
    "why": "This is a cheap growing-rank control with exact evidence in favor: G₈=5040+147518z+416724z²+85680z³ has alternating signs at −5, −1, −1/10, 0, proving three negative roots.",
    "compute": "Let c(b,k) be unsigned Stirling numbers of the first kind and w_d=x+⋯+x^{d−1}, with w₁=0. Set T₁=1 and T_b=Σ_{k<b}c(b,k)w_{b−k}T_k. Then H*_n=Σ_{k=1}^n c(n,k)T_k by Theorem 4.1: c(b,k) sums the absolute Möbius weights of coarsenings from b blocks to k. Extract G_n in gamma degree for rank n−1.",
    "progress_signal": "Report n and the Sturm variations at −∞ and 0 for the square-free part of G_n. A difference below its degree certifies failure; equality excludes that n only."
  },
  {
    "idea": "Search individual PG(r−1,q) at growing rank, prioritizing q=2.",
    "why": "At fixed rank, sufficiently large fields satisfy the conjecture: after rescaling, the gamma polynomial tends to the matching generating polynomial of a path, with simple negative roots. This makes large q a lower priority than small q.",
    "compute": "Put u=1/q, P₀=1, and P_n=1+Σ_{j=0}^{n−2}[n choose j]_u P_j(x)(x+⋯+x^{n−j−1}). Then P_r=q^{−binom(r,2)}H*. Extract G_r and set R_r(u,z)=G_r(u,z/u). Its limit at u=0 is Σ_k binom(r−1−k,k)z^k: each eligible k-descent set attains k inversions uniquely by disjoint adjacent swaps.",
    "progress_signal": "For a full fixed-rank decision, isolate discriminant zeros of R_r on 0<u≤1/2, test the complementary intervals, and check admissible boundary values separately. A failure requires an actual prime power q and a deficient negative-root Sturm count at u=1/q; the limiting polynomial is not a counterexample."
  }
]
