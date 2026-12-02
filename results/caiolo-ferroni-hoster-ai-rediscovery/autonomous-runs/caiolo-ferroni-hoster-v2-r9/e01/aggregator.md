[
  {
    "idea": "Search products and truncations with a projective factor, starting with the rank-7 truncation of PG(5,q) ⊕ U_{2,m+1}. Use the same computation for U_{2,m+1} ⊕ PG(6,q), the rank-6 truncation of PG(2,q) ⊕ PG(3,s), and the rank-6 truncation of PG(5,q) ⊕ U_{n,n}.",
    "why": "The first family has a specific collision to probe: at fixed m, its normalized H* tends to (1+x)^4(1+7x+x²) as q grows. The independent line size can change how the four roots near −1 split. All four searches cost at most 24 flat types per specialization.",
    "compute": "Use this incidence-inversion test throughout the list. Let Z_uv count type-v flats above a fixed type-u flat. For comparable types with rank gap d, set W_uv=Z_uv(−1)^d(1+x+⋯+x^d) and V_uv=Z_uv(−x)^d; set other entries to zero. Then H*=(W⁻¹V)_{bottom,top}, directly from the sign-twisted reversed characteristic kernel. Here Z is the product of the two subspace-extension counts: use Gaussian binomials for projective factors, ordinary binomials for the Boolean factor, and m+1 for the points of the line. Retain product types strictly below the target rank and give each one extension to the unique top.",
    "progress_signal": "Extract G from H*=(1+x)^{r−1}G(x/(1+x)²). In the first family G is cubic and affine in m, so isolating the roots of disc(G) in m tests all integers m≥2 at a fixed prime power q. Report an admissible parameter, G, and its negative discriminant. For the rank-9 quartic, use S=G/gcd(G,G′): a Sturm count on (−∞,0) below deg S certifies failure. This works because matroid gamma coefficients are nonnegative and G(0)>0. A repeated limiting root alone is not a failure."
  },
  {
    "idea": "Search hyperplane deletions with full upper intervals: pencil deletions in rank r≥6, then rank-7 evaluation-hyperplane deletions.",
    "why": "Only one row of the flat-count matrix changes. This merges the parallel-affine-layer, retained-pencil-direction, and deleted-pencil proposals: retaining k directions omits d=p+1−k pencil hyperplanes, and the rank counts depend only on k. Evaluation hyperplanes give a different perturbation for almost no extra computational cost.",
    "compute": "Over F_p delete the union of d hyperplanes, 1≤d<p. Write [a:b] for a Gaussian binomial at p, zero out of range. For a pencil, the number of rank-j flats is N_j=[r:j]−d[r−1:j]+(d−1)[r−2:j] for j>0. For the evaluation family take polynomials of degree <7, p≥7, and delete f(i)=0 for i=0,…,d−1; then N_j=Σ_{s=0}^{min(d,7−j)}(−1)^s binom(d,s)[7−s:j]. Every subspace not contained in a deleted hyperplane is spanned by surviving points, since at most p proper subspaces cannot cover it. Thus use Z_0j=N_j and Z_ij=[r−i:j−i] for 0<i≤j in the incidence test.",
    "progress_signal": "At fixed p, the pencil gamma discriminant has degree at most two in d at rank 6 and four at rank 7; the evaluation-family cubic discriminant has degree at most 24 in d. Isolate negative intervals and check them for an integer 1≤d<p. A negative interval containing no admissible integer is not a counterexample."
  },
  {
    "idea": "Test PG(5,q) with n generic points added on one rational line L.",
    "why": "The entire rank-6 polynomial is affine in n. Two computations per field size therefore decide every line size, including arbitrarily large ones.",
    "compute": "Use added points [1:t_i:0:0:0:0] with algebraically independent t_i over F_q. A spanned subspace is either rational or the span of one added point and a rational subspace U disjoint from L. In the latter case its rational points span exactly U. Two distinct added points already span L, so a flag of nonrational flats uses only one added-point label. Compute H_0 and H_1 by incidence inversion on these flats, grouping rational U by (dim U,dim(U∩L)); then H_n=H_0+n(H_1−H_0).",
    "progress_signal": "For a,b,c the coefficients of x⁰,x¹,x² in H_n, the gamma discriminant is D=b²+2ab+5a²−4ac. It is at most quadratic in n. Its integer sign ranges give either an explicit (q,n,D<0) or an exclusion of every n at that q."
  },
  {
    "idea": "Search the rank-7 laminar family formed by truncating U_{3,a} ⊕ U_{3,b} to rank 5, adjoining U_{3,c} by direct sum, then truncating to rank 7.",
    "why": "The intermediate truncation distinguishes the b and c branches. Three independently variable sizes cost just 27 exact evaluations to interpolate.",
    "compute": "Use block ranks i,j,k∈{0,1,2,3}, with 3 denoting a full block. Below the top require i+j<5 or i=j=3, and h+k<7 for h=min(5,i+j); the rank is h+k. For a block of size n, a transition u→v has weight binom(n−u,v−u) for u≤v<3 and weight 1 for v=3. Multiply the three weights to obtain Z. Each flag selects at most two individual labels per block before filling it, so each gamma coefficient has degree at most two in each size.",
    "progress_signal": "Interpolate the gamma cubic on {4,5,6}³. At fixed a,b, isolate the discriminant roots in c rather than imposing a search cutoff. An integer triple a,b,c≥4 with negative discriminant is decisive."
  },
  {
    "idea": "Search rank-8 expansions of the doubled Vámos block polymatroid.",
    "why": "This tests a different source of asymmetry: five block pairs have rank 6 but the sixth spans. Rank 8 still requires only a cubic test, and 49 evaluations recover both size parameters.",
    "compute": "Give blocks A,B,C,D sizes m,m,n,n with m,n≥8. Set d(∅)=0, singleton values 4, pair values 6 except d(CD)=8, and larger-set values 8. For block counts u use R(u)=min_J(d(J)+Σ_{i∉J}u_i). Enumerate u_i∈{0,1,2,3,N_i}, where N_i is the block size. Keep u exactly when adding one element in any nonfull block raises R. For retained v≥u, set Z_uv=∏_i binom(N_i−u_i,v_i−u_i). Apply incidence inversion at rank R(u).",
    "progress_signal": "A flag selects at most three individual labels per block, so the gamma cubic has coefficient bidegrees at most (6,6) in m,n. Interpolate on {8,…,14}² and isolate negative discriminant intervals in one variable at fixed values of the other. Report the integer pair and specialized cubic, not just a negative value at real parameters."
  },
  {
    "idea": "Test the rank-7 two-sums PG(3,q) ⊕₂ PG(3,s) along a marked point e, with q and s independent prime powers.",
    "why": "Flats that span the deleted point and flats that avoid it have different extension behavior. Both field sizes can vary without increasing the 31-state computation.",
    "compute": "Use types A(a) for subspaces of dimensions a_i avoiding e on both sides, and B(b) for subspaces of dimensions b_i+1 containing e on both sides, with e deleted. Coordinates range from 0 to 3; omit B(0,0). Ranks are Σa_i and 1+Σb_i. Here count subflats of a fixed target instead of supersets of a fixed source; the same matrix product computes the bottom-to-top entry by convolution. With C(a,b)=∏_i[b_i:a_i]_{q_i}, (q_1,q_2)=(q,s), the A→A and B→B entries are C, A→B is C∏_i q_i^{a_i}, and B→A is zero.",
    "progress_signal": "The constant term should be (qs)^6−(qs)^3. For each q, isolate the negative intervals of the cubic gamma discriminant in s and check for a prime power. The specialized cubic and negative discriminant certify the two-sum."
  },
  {
    "idea": "Decide the one-parameter family of intermediate monomial arrangements A₇³(m), m≥3.",
    "why": "This costs more states than the preceding tests, but seven evaluations determine the entire infinite family, not just a slice.",
    "compute": "Use the vector matroid on e₁,e₂,e₃ and e_i−ζ^a e_j for i<j and 0≤a<m, with ζ a primitive m-th root. Encode flats by a zero block and a partition of the remaining coordinates into free blocks. A singleton zero block is allowed only at 1, 2, or 3. Rank is 7 minus the free-block count. In a valid coarsening, absorbing blocks into the zero block has weight 1; merging k old free blocks into a new free block has weight m^{k−1}. Multiply these weights for Z. The zero-block marker gives at most Bell(8)=4140 patterns.",
    "progress_signal": "The phase exponent along a proper flag is at most six. Interpolate the gamma cubic at m=3,…,9 and isolate the zeros of its degree-at-most-24 discriminant. This gives either an integer witness or an exact whole-family exclusion."
  },
  {
    "idea": "Test rank-6 truncations of deleted-tip line bouquets with m two-point legs and n q-point legs.",
    "why": "Choosing a single point on a new leg has q realizations, while filling that leg has only one. The parameter q is an arbitrary integer here, not a field size, so every integer in a failing interval is usable.",
    "compute": "Use vectors e_i+t e₀ on each leg for t=1,…,2 or 1,…,q, omitting e₀. Take m,n≥1, m+n≥6, q≥3. Proper types A_ij select one point on each occupied leg and have rank i+j; B_ij fill the occupied legs and have rank i+j+1, with i+j>0. Keep ranks below 6. For (i,j)→(k,l), put C=binom(m−i,k−i)binom(n−j,l−j). The A→A weight is C·2^{k−i}q^{l−j}, A→B and B→B have weight C, and B→A is impossible. Give each type one extension to the top.",
    "progress_signal": "Use the rank-6 discriminant D from the enriched-line test. At fixed m,n it has degree at most ten in q, since a proper flag adds at most five legs. Isolate its negative intervals and test for integers q≥3."
  },
  {
    "idea": "Test rank-7 truncations of m projective planes sharing a line, with independent directions off the line.",
    "why": "Entering a new plane before spanning the common line has up to q² choices, versus one afterward. Only 18 proper types are needed; the fixed-q large-m limit favors real-rootedness, so finite collision intervals are the target.",
    "compute": "In D ⊕ F_q^m with dim D=2, take the points of the planes P(D+⟨e_i⟩), m≥6, and cap rank at 7. A proper type (c,k) records intersection dimension c with D and the number k of active planes; its rank is c+k. For c′≥c, k′≥k the extension count is [2−c:c′−c]_q binom(m−k,k′−k) q^{(2−c′)(k′−k)}. Use these counts below rank 7 and one top.",
    "progress_signal": "At each prime power q, the gamma cubic has coefficient degrees at most six in m. Isolating its discriminant roots tests every integer m≥6, rather than relying on the favorable limit."
  },
  {
    "idea": "Extend the braid-matroid search to M(K_N), starting at N=9.",
    "why": "This is a cheap high-rank sweep, but the first proposed extension already supports the conjecture: for K₈ the gamma polynomial is 5040+147518t+416724t²+85680t³, with signs −,+,−,+ at −∞,−1,−1/4,0.",
    "compute": "Let c(b,k) be unsigned Stirling numbers of the first kind and g_d=x+⋯+x^{d−1}, with g₁=0. Compute U₁=1, U_b=Σ_{k<b}c(b,k)g_{b−k}U_k, and H_N=Σ_{k=1}^N c(N,k)U_k. The weights count coarsenings by absolute Möbius number: merging s blocks contributes (s−1)!. Sliding coefficient sums give all rows through N in O(N³) integer operations.",
    "progress_signal": "Extract gamma using rank N−1. Report the first N whose square-free gamma polynomial has a Sturm count deficit, together with the polynomial and both endpoint sign lists. A full count excludes that N only."
  },
  {
    "idea": "Test projective geometries PG(r−1,q) at small field size and increasing rank, starting with q=2 and r≥5.",
    "why": "Increasing q alone is less promising: at fixed r the rescaled gamma polynomial tends to the matching generating polynomial of a path, with simple negative zeros. This does not give a rank-uniform exclusion.",
    "compute": "Set h₀=1 and h_n=Σ_{d=1}^n [n:d]_q h_{n−d} ∏_{i=1}^{d−1}(q^i x−1). The product is precisely the reduced sign-twisted reversal of the characteristic polynomial of a d-dimensional subspace interval. Thus h_r=H* without flat enumeration.",
    "progress_signal": "Apply the square-free gamma Sturm test at each (r,q). For a whole fixed-rank check, isolate the gamma discriminant roots in q≥2, test one sample per complementary interval, and test exceptional prime powers separately."
  },
  {
    "idea": "Keep uniform matroids, including free matroids, as a validation control only.",
    "why": "Corollary 6.11 already establishes real-rootedness for all U_{r,n}; nonnegative coefficients and positive constant term rule out nonnegative zeros in positive rank. Searching this family cannot refute the conjecture.",
    "compute": "For 1≤r≤n use Z_ij=binom(n−i,j−i) for i≤j<r and one top. In the Boolean case n=r, the result must equal the Eulerian polynomial; rank zero gives 1.",
    "progress_signal": "Any Sturm deficit here diagnoses a kernel, rank, or counting error. Passing is evidence for the implementation, not new evidence about unresolved matroids."
  }
]
