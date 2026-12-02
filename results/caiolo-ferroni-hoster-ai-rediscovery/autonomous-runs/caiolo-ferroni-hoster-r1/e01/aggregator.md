[
  {
    "idea": "Freely add m points to PG(r−1,q), for r=6,7: take the rank-r truncation of its direct sum with a free matroid.",
    "why": "Start here: both ranks have a cheap exact test, and m≈q^k for 1≤k<r gives targeted search scales. At each such scale, flags using k−1 and k free points in their largest proper flat compete in leading order.",
    "compute": "Use this common recurrence for the list. Let N_uv count flats of type v above a fixed flat of type u, d_uv be their rank gap, and S_d=1+x+⋯+x^d. Set P_top=1 and P_u=(−x)^d_u,top − Σ_{v>u} N_uv(−1)^d_uv S_d_uv P_v. This is the defining inversion: with Z(t)_uv=N_uv t^d_uv, the twisted reversed kernel is Z(−x)⁻¹Z(−1), so [(Z(−1)−xZ(−x))/(1−x)]P=Z(−x) in the top column. Here proper types are (i,j), projective dimension and free-point count, with i+j<r. Extensions to (k,l) have weight [r−i:k−i]_q binom(m−j,l−j), where brackets denote Gaussian binomials; the top has weight one.",
    "progress_signal": "Extract G from P_bottom=(1+x)^(r−1)G(x/(1+x)^2). By gamma positivity and G(0)>0, a negative discriminant in actual degree two or three is an exact failure certificate. At fixed q the discriminant has m-degree at most 10 or 24, respectively: a proper flag chooses at most r−1 free points. Isolate negative intervals and report an integer m, its G, and its discriminant."
  },
  {
    "idea": "Take the rank-7 truncation of V₈ ⊕ PG(3,q) for every prime power q.",
    "why": "This tests a nonrepresentable restriction against a variable projective geometry, yet one polynomial of degree at most 24 decides the entire family.",
    "compute": "Use the Vámos matroid on pairs A,B,C,D whose excluded bases are AB, AC, AD, BC, BD, denoting pair-unions. Enumerate its flats from the 256 subsets. A proper type is (F,i) with rk(F)+i≤6. Its extension count to (F′,j) is [4−i:j−i]_q when F⊆F′ and j≥i, and zero otherwise. Apply the common recurrence. Each coefficient of the gamma cubic has q-degree at most six, the degree of a full flag count in dimension four.",
    "progress_signal": "Sturm-isolate the negative intervals of the cubic discriminant in q. A prime power in one gives an exact witness; if none contains a prime power, this rules out every q, not just sampled fields."
  },
  {
    "idea": "Test PG(6,q) ⊕ U₂,ₙ for prime powers q and n≥3.",
    "why": "This rank-9 product targets a specific instability: after division by q²¹(n−1), the limit as q,n grow is (1+x)^4(1+17x+47x²+17x³+x⁴). The fourfold root at −1 motivates the search but is not itself a failure.",
    "compute": "Use all 24 product types (i,j), 0≤i≤7, 0≤j≤2. Multiply the projective extension count [7−i:k−i]_q by the uniform-block count, which is n for 0→1 and one for every other comparable pair. Compute the gamma quartic G. At fixed q its coefficients are affine in n, since a flag can select a uniform-block atom only once.",
    "progress_signal": "Form the Hermite matrix (s_{i+j}) of G, where s_k are Newton sums and s_0=deg G. Isolate sign intervals of its principal minors in n, clearing denominators by positive squares. An integer n with a negative principal minor certifies nonreal roots; a quartic discriminant alone can miss two conjugate pairs."
  },
  {
    "idea": "Truncate two independently sized uniform or projective blocks: Tr₆(U₃,ₘ ⊕ U₄,ₙ), Tr₇(U₄,ₘ ⊕ U₄,ₙ), and Tr₇(PG(3,q) ⊕ PG(3,s)).",
    "why": "One small rank-pair calculation covers all three. The uniform cases have especially low interpolation cost and are not truncations of a single Boolean lattice; the projective case allows arbitrarily unequal field sizes.",
    "compute": "Keep pairs of block ranks below the truncation rank and adjoin one top. Multiply the two block extension counts. For a uniform block of rank a and size N, i→k has weight binom(N−i,k−i) for i≤k<a and one for k=a. For a projective block of rank four use [4−i:k−i]_q. Recover the uniform gamma coefficients, not their discriminant, on a 3×4 or 4×4 consecutive integer grid: their respective bidegree bounds are (2,3) and (3,3).",
    "progress_signal": "Form the quadratic or cubic discriminant after interpolation. Fix one block size and isolate every negative interval in the other, checking admissible integers for uniform blocks or prime powers for projective blocks."
  },
  {
    "idea": "Delete a flat from projective geometry and truncate to rank 7, or retain selected directions of a two-dimensional quotient in rank 6 or 7.",
    "why": "The pencil-deletion, quotient-direction, and parallel-affine-slice proposals share one calculation. Once a flag has a nonempty smallest flat, all its proper extensions are ordinary subspace extensions.",
    "compute": "In ambient dimension n, deleting an s-space gives N_i=[n:i]_q−[s:i]_q choices for the first rank-i flat, i>0. For the quotient construction take n=r∈{6,7}, q prime, and retain points projecting onto t of the q+1 directions, excluding the kernel, with 2≤t≤q+1. Put h=q+1−t. Then N_i=[r:i]_q−h[r−1:i]_q+(h−1)[r−2:i]_q, including h=0. In both cases use N_i for bottom-to-proper transitions and [n−i:j−i]_q thereafter; the truncated top is unique.",
    "progress_signal": "For quotient directions, G is affine in t, so its discriminant has degree at most two or four in t. For a deleted flat at fixed q and codimension n−s, the cubic discriminant has degree at most 24 in Q=q^n. Isolate negative intervals and test admissible integers t or powers Q, respectively."
  },
  {
    "idea": "Complete rank-7 affine geometry by a binary geometry at infinity: retain PG(6,q) outside a hyperplane H and PG(5,2) inside H, with q=2^m, m≥2.",
    "why": "Flats at infinity and affine flats have different extension counts. Only two types per proper rank are needed, and a single univariate calculation covers every extension field.",
    "compute": "Treat the bottom as at infinity. For i<j≤6 the counts for infinity→infinity, infinity→outside, outside→infinity, and outside→outside are [6−i:j−i]_2, [7−i:j−i]_q−[6−i:j−i]_q, 0, and [7−i:j−i]_q. Use these in the common recurrence and form the gamma cubic. Each chain weight has q-degree at most 21, so its discriminant has degree at most 84.",
    "progress_signal": "Isolate the negative discriminant intervals once and intersect them with {4,8,16,…}. An intersection supplies an explicit field and certificate; an empty intersection excludes the whole family."
  },
  {
    "idea": "Search the braid matroids M(K_N), starting at N=9.",
    "why": "This is the cheapest increasing-rank search. N=8 need not be retried: its gamma polynomial 5040+147518z+416724z²+85680z³ has signs −,+,−,+ at −5,−1,−1/10,0, certifying three negative roots.",
    "compute": "Use one state per block count rather than enumerate partitions. A partition with b blocks has exactly Stirling₂(b,k) coarsenings with k blocks. Thus F₁=1 and F_b=(−x)^(b−1)−Σ_{k=1}^{b−1} Stirling₂(b,k)(−1)^(b−k)S_{b−k}F_k. The requested polynomial is F_N.",
    "progress_signal": "For the squarefree part L of F_N, record the Sturm variations at −∞ and 0. Since F_N(0)>0, a drop smaller than deg L, together with N and F_N, certifies failure. Equality excludes just that N."
  },
  {
    "idea": "Take the rank-6 two-sum PG(2,q) ⊕₂ PG(3,s) for independently chosen prime powers q,s.",
    "why": "Deleting the shared point couples the two geometries differently from truncation, while only 23 flat types and a quadratic root test are needed.",
    "compute": "Use types (i,j,c) for the two dimensions and their common shared-point membership bit. The rank is i+j−c; omit (1,1,1), the deleted point alone. In a factor of dimension d and order Q put A=[d−i:k−i]_Q and B=[d−i−1:k−i−1]_Q, with invalid indices zero. The extension counts for bits 00,01,10,11 are A−B,B,0,A. Multiply the two factor counts and apply the common recurrence.",
    "progress_signal": "For h_i=[x^i]P_bottom the quadratic gamma discriminant is h₁²+2h₀h₁+5h₀²−4h₀h₂. At fixed q, isolate its negative intervals in s and check for a prime power."
  },
  {
    "idea": "Expand doubled Vámos ranks into rank-8 matroids, using either four pair-blocks or eight element-classes.",
    "why": "These are distinct nonrepresentable-rank constructions with the same exact counting method. Try the four-block version first: it has at most 625 candidate flat types, versus 6561 for eight classes.",
    "compute": "On blocks indexed by I use R(a)=min_{J⊆I}(f(J)+Σ_{i∉J}a_i). For four blocks take f(J)=2rk_V₈(union of the indicated pairs) and sizes (n,n,m,m), n,m≥4. For eight classes take f(J)=2rk_V₈(J), with sizes t on A∪B and t² on C∪D, t≥3. A flat count in class i is below f({i}) or is the full class size. Retain a type exactly when adding one element in any unfilled class raises R. For retained a≤b the upward count is ∏ᵢ binom(size_i−a_i,b_i−a_i).",
    "progress_signal": "Test the four-block slice m=n² and the eight-class parameter t by univariate cubic-discriminant isolation. In the latter, each class can contribute its size only once along a flag, so the gamma coefficients have t-degree at most 12; evaluations at 3,…,15 recover them exactly."
  },
  {
    "idea": "Vary rank and block multiplicity in U₃,ₙ^⊕a ⊕ PG(2,q)^⊕b, with a,b≥1 and n≥4.",
    "why": "The projective block approaches a double root at −1 while the uniform block does not. Convolution powers make it inexpensive to test many copies without assuming the dual Chow polynomial is multiplicative.",
    "compute": "For each block B build its four-rank extension matrix Z_B(t) as in the common recurrence and set J_B=Z_B(−1)⁻¹Z_B(−x). Write T_B(k)=(J_B^k)_{0,3}. For R=3(a+b), compute H*=(1−x)Σ_{k=1}^R x^(k−1)T_U(k)^a T_PG(k)^b modulo x^R. This is exact: J is the inverse twisted kernel, its convolution powers factor over the product, and deg H*=R−1.",
    "progress_signal": "An explicit (a,b,n,q), its H*, and a squarefree Sturm count below the squarefree degree on (−∞,0) certify failure. Prioritize unequal multiplicities rather than testing only identical blocks."
  },
  {
    "idea": "Independently thicken the seven coordinate lines of an odd cycle: take e_i and e_i+j e_{i+1} in rational dimension seven, 1≤j≤n_i, cyclically.",
    "why": "Seven thicknesses can vary independently, but only binary-thickness matroids need flat enumeration. Adjacent versus separated thick lines give distinct one-parameter slices to test.",
    "compute": "Compute H* by rational flat enumeration at n=1_S for S⊆[7]; dihedral symmetry leaves only 18 binary cases. Interpolate multiaffinely in the n_i. Indeed, two labels on an edge span its endpoints, and one label on every edge has determinant 1+∏j_i≠0. Outside the spanned coordinate vertices, selected edges therefore form a forest with one label per edge. A nested flag chooses that label at most once, so its count has degree at most one in each thickness.",
    "progress_signal": "The gamma cubic discriminant has degree at most four in each n_i. Fix six thicknesses and isolate in the seventh; a nonnegative integer in a negative interval gives a fully specified rational vector matroid and certificate."
  },
  {
    "idea": "Thicken the edge bundles of K₃,₃ into a rank-6 transversal matroid, with size a on a perfect matching and b on the remaining edges, a,b≥3.",
    "why": "This varies two incidence patterns without changing rank. The quadratic test is cheap after preprocessing, but the up-front matching enumeration makes it a lower priority.",
    "compute": "An element may be assigned to either endpoint of its edge, with distinct assigned vertices. Encode each bundle as empty, singleton, or full. Compute rank by maximum matching using 0, 1, or 2 copies per bundle; further copies cannot raise rank. Of the 3^9 types retain those where incrementing any nonfull coordinate raises rank. An upward extension has one factor of the bundle size for each empty→singleton transition and no other choice factors. Apply the common recurrence.",
    "progress_signal": "Each bundle contributes its size at most once per flag. Interpolate the three gamma coefficients, of bidegree at most (3,6), on {3,…,6}×{3,…,9} before forming the discriminant. At fixed a, isolate all negative intervals in b and check them for integers b≥3."
  }
]
