[
  {
    "idea": "Test the rank-nine products PG(6,q) ⊕ U_{2,m}, starting with small m and increasing prime powers q.",
    "why": "This has the clearest root collision to investigate and needs only 24 interval types. For fixed m, the coefficient of q^21 in the quartic gamma polynomial is (m−1)+(13m−6)t+15mt². Two gamma roots therefore escape to infinity; the limit does not decide whether they stay real.",
    "compute": "Let A_i=q^binom(i,2), (B_0,B_1,B_2)=(1,1,m−1), and C(j,b)=m for (j,b)=(2,1), otherwise 1. Grouping the paper's Möbius-weighted chains by penultimate flat gives H_ij=A_i B_j+Σ [i choose a]_q C(j,b) A_(i−a) B_(j−b) H_ab (x+⋯+x^(d−1)), over a≤i, b≤j, d=i+j−a−b≥2. Extract G from H_72=(1+x)^8 G(x/(1+x)²).",
    "progress_signal": "For R=G/gcd(G,G′), report q, m≥3, G, and exact Sturm variations with V(−∞)−V(0)<deg R. Equality rules out that pair. This counts roots even at repeated-root parameters."
  },
  {
    "idea": "Test the rank-six union of m hyperplanes in a projective pencil over F_q, for prime q and 2≤m≤q+1.",
    "why": "This is the cheapest whole-parameter test: there are only 15 flat types, and at most four integer values of m decide whether any m fails for a given q.",
    "compute": "In F_q^4 ⊕ F_q² retain the projective points projecting to zero or to one of m chosen lines. Index flats by kernel-intersection and projection dimensions (j,e). Inside (J,E), the count of type (j,e) is [J choose j]_q q^((J−j)e), multiplied by m if (E,e)=(2,1), for j≤J and e≤E. Multiply counts down chains from (4,2) to get flag counts f(T), with f(∅)=1. Here and below the paper's flag transform is β(U)=Σ_{T⊆U}(−1)^(|U|−|T|)f(T), G(t)=Σ_S β([r−1]∖S)t^|S| over nonconsecutive S⊆[r−2]; H*=(1+x)^(r−1)G(x/(1+x)²).",
    "progress_signal": "For G=g₀+g₁t+g₂t² compute D=g₁²−4g₀g₂. A chain enters projection dimension one at most once from dimension two, so each g_i is affine in m. Minimize D at the endpoints and, for an interior convex vertex, the two adjacent integers. A negative minimum gives q, m, G and an exact certificate; a nonnegative minimum excludes the entire q-slice."
  },
  {
    "idea": "Test projective geometries glued along a common flat, prioritizing the rank-seven two-sum PG(3,q) ⊕₂ PG(3,s).",
    "why": "Deleting the shared point changes the Möbius weights, while independent field orders permit highly unequal line sizes. One incidence computation covers both the two-sum and the proposed truncations that retain the common flat.",
    "compute": "Write the top type as (d,a,b): common vector dimension d and quotient dimensions a,b. Inside type (D,I,J), the number of subflats of type (e,i,j) is [D choose e]_q [I choose i]_q [J choose j]_s q^((D−e)i)s^((D−e)j) for componentwise containment. Rank is e+i+j. For the two-sum use top (1,3,3) and remove only (1,0,0), leaving 31 types. For retained-flat truncations keep all types strictly below the truncation rank: use rank 7 with (1,3,4) and q,s powers of two; rank 6 with (2,a,b), a,b≥2 and q=s; or rank 5 with d,a,b≥1, d+a+b≥5 and q=s. Multiply subflat counts down each proper flag and apply the flag transform.",
    "progress_signal": "The gamma polynomial is at most cubic. A negative discriminant in its actual quadratic or cubic degree certifies failure. For the two-sum, fix s and isolate the negative intervals in q, checking that one contains a prime power. An exact control for the retained rank-five case is (q,d,a,b)=(2,1,2,2), giving G=64+560t+225t² and D=256000>0."
  },
  {
    "idea": "Test rank-seven truncations of unequal pencils of lines with their common point deleted.",
    "why": "Four integer parameters vary flag weights, but the discriminant is cubic-polynomial data from at most 49 flat types. In particular, increasing one line size does not increase the number of types.",
    "compute": "Take columns e_i+j e_0 on a legs of size m and b legs of size n, omitting e_0, with a,b≥1, a+b≥7 and 2≤m<n. Below rank seven the flats are transversals T_ij of rank i+j and nonempty whole-leg unions W_ij of rank i+j+1. For upper indices k≥i,l≥j put C=binom(a−i,k−i)binom(b−j,l−j). Upward counts are C m^(k−i)n^(l−j) for T→T, C for T→W or W→W, and zero for W→T. Multiply these counts from T_00 along strict chains to obtain f(T) and the rank-seven gamma polynomial.",
    "progress_signal": "Fix a,b,m and isolate the negative intervals of the gamma discriminant in n. An integer n>m in one gives an explicit column matroid and certificate. Check actual degree separately at a vanishing leading coefficient."
  },
  {
    "idea": "Test rank-six bicircular matroids on a six-cycle with independent edge multiplicities m₁,…,m₆≥2.",
    "why": "Adjacent and disjoint bundles have different ranks, so the placement of large bundles matters, not just their sizes. Six independent parameters still lead to a quadratic sign test in any one multiplicity.",
    "compute": "Encode each bundle by 0, 1 or 2 for empty, singleton or full. Calculate profile rank R as the sum of min(edge count, vertex count) over connected components, using two edges for a full bundle. Keep a profile a iff R(a+e_i)>R(a) whenever a_i<2. Sum over increasing flat-profile chains of the required ranks, weighting each by the product of m_i over coordinates that are singletons anywhere in the chain. Apply the flag transform. Each gamma coefficient is multiaffine, so 64 evaluations on {2,3}^6 recover it exactly.",
    "progress_signal": "With five multiplicities fixed, solve g₁²−4g₀g₂<0 exactly in the sixth. An integer solution ≥2, the ordered six-tuple, and its three gamma coefficients certify a counterexample."
  },
  {
    "idea": "Test rank-eight expansions of the doubled Vámos pattern on four blocks of sizes (m,m,n,n), m,n≥4.",
    "why": "Five block pairs have rank six while the sixth spans. This gives a different incidence pattern from the projective examples, with two independently variable block sizes and at most 625 profiles.",
    "compute": "Set p(∅)=0, p(singleton)=4, p({3,4})=8, p(other pair)=6, and p(S)=8 for |S|≥3. Use the integral polymatroid expansion rank R(a)=min_S(p(S)+Σ_{i∉S}a_i). For block sizes N_i retain profiles a_i∈{0,1,2,3,N_i} satisfying R(a+e_i)>R(a) whenever a_i<N_i. Inside flat profile b the number of subflats of retained profile a≤b is ∏ binom(b_i,a_i). Multiply these counts down flags from the full profile and apply the rank-eight flag transform.",
    "progress_signal": "Compute the cubic gamma discriminant as a polynomial in n for fixed m. Isolate negative intervals and test for integers n≥4; report m,n,G and the negative integer discriminant rather than approximate roots."
  },
  {
    "idea": "Test rank-seven evaluation-hyperplane deletions over F_p, beginning with the densest slice m=p−1.",
    "why": "Inclusion–exclusion gives every required flag count without constructing a flat. The densest slice is a single polynomial sign problem even for arbitrarily large primes.",
    "compute": "For primes p≥11 and 7≤m≤p−1 retain projective classes of polynomials of degree ≤6 nonzero at 0,…,m−1. In the reversed flat lattice the number of rank-k elements, 1≤k≤6, is N_k=Σ_{j=0}^k(−1)^j binom(m,j)[7−j choose k−j]_p by Vandermonde independence. For nonempty T={t₁<⋯<t_l}, its reversed-lattice flag count is N_(t_l)∏_{i<l}[t_(i+1) choose t_i]_p. Use this count at {7−t:t∈T} for the original lattice's f(T) before applying the flag transform.",
    "progress_signal": "Isolate the negative intervals of disc(G) after substituting m=p−1, then check for an admissible prime. If that slice passes, fixing p leaves a discriminant of degree at most 24 in m. Rank reversal is essential to certifying the requested polynomial."
  },
  {
    "idea": "Test rank-six truncations of projective geometry with one subspace deleted.",
    "why": "Deleting a subspace changes each flag count through its smallest rank only. At fixed field order and codimension, one degree-at-most-ten sign test handles all ambient dimensions.",
    "compute": "In F_q^n delete the points of an s-dimensional subspace and truncate to rank six, where n≥6 and 0≤s<n. For T={t₁<⋯<t_k}⊆[5], f(T)=([n choose t₁]_q−[s choose t₁]_q)∏_{i=2}^k[n−t_(i−1) choose t_i−t_(i−1)]_q. Apply the flag transform. At fixed c=n−s write N=q^n and q^s=N/q^c in the Gaussian products.",
    "progress_signal": "Isolate the intervals where D(N)=g₁²−4g₀g₂<0 and check them for powers q^n with n≥max(6,c). Only an admissible power certifies failure; intervals containing none exclude that entire (q,c)-slice."
  },
  {
    "idea": "Use one Dowling-lattice search for cyclic Dowling matroids and complete-graph cycle matroids.",
    "why": "The vector configuration e_i, e_i−ζ^a e_j (i<j, 0≤a<m) specializes at m=1 to M(K_(r+1)). The recurrence is inexpensive, but the existing exact evidence lowers priority: rank five passes for all m, and K₈ passes as well.",
    "compute": "Set c(j,k)=[u^k]∏_{i=0}^{j−1}(u+1+im), the total absolute Möbius weight to corank k. Put T₀=1 and T_j=Σ_{k=0}^{j−2}c(j,k)(x+⋯+x^(j−k−1))T_k. Then H_r=Σ_{k=0}^r c(r,k)T_k. Search r≥6 for m≥3 and r≥8 for m=1. Extract G using H_r=(1+x)^(r−1)G(x/(1+x)²).",
    "progress_signal": "Use a square-free Sturm count at fixed (r,m), or isolate signs of gamma Hermite principal minors in m to cover a whole rank. A negative minor certifies nonreal roots. The K₈ control is G=5040+147518t+416724t²+85680t³, with signs −,+,−,+ at −5,−1,−1/10,0."
  },
  {
    "idea": "Test rank-seven truncations of the graphic matroids of K_(a,b), with 3≤a≤b and a+b≥9.",
    "why": "Part sizes tune the relative frequencies of tree and four-cycle restrictions. The search is exact with bounded-size graphs, though it requires more bookkeeping than the other cubic tests.",
    "compute": "A proper flat consists of disjoint mixed vertex blocks. A block with i left and j right vertices contributes rank i+j−1; total proper rank is ≤6. A type with m_ij such blocks uses I left and J right vertices and has multiplicity (a)_I(b)_J/∏[(i!j!)^m_ij m_ij!], with falling factorials. For each nonempty flag rank set, group by its highest flat and count the remaining flag in the product of the block lattices L(M(K_(i,j))). These local graphs use at most 12 vertices in total. Apply the flag transform.",
    "progress_signal": "Since I,J≤6, the cubic gamma discriminant has degree at most 24 in either part size. At fixed a, isolate its negative intervals in b and check the integer constraints. A nonreal zero of a block's characteristic polynomial alone is not a certificate."
  }
]
