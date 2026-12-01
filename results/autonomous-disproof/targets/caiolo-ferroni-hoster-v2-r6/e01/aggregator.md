[
  {
    "idea": "Test a projective geometry plus a uniform line near a known multiple-root limit. Start with the rank-7 truncation of PG(5,q) ⊕ U₂,ₙ at n=q+1, then vary n. Use the same computation for the untruncated PG(6,q) and PG(8,q) products.",
    "why": "The truncated diagonal has exact coefficientwise limit q⁻¹⁶H*(x) → (1+x)⁴(1+7x+x²). This identifies a fourfold zero whose splitting can be tested with only a cubic discriminant. The two untruncated families give higher-degree tests at little extra enumeration cost. The limit itself is not a counterexample.",
    "compute": "For projective vector dimension d=6,7,9, count flags downwards from (d,2). Inside (a,b), the multiplicity of (i,j) is [a choose i]_q times n if (b,j)=(2,1), and times 1 otherwise. Use only proper ranks i+j<r. Here and below, the flag test is: compute flag counts f(T), put β(D)=Σ_{T⊆D}(−1)^(|D|−|T|)f(T), and form G(y)=Σ_S β([r−1]∖S)y^|S| over nonconsecutive S⊆[r−2]. Theorem 4.9 gives H*(x)=(1+x)^(r−1)G(x/(1+x)²). Each flag uses at most one distinct line point, so two evaluations in n determine G for every n at fixed q.",
    "progress_signal": "For the truncation, isolate the negative intervals of disc(G) and test them for integers n≥3. For the quartic and quintic, report an admissible (d,q,n), exact G, and a Sturm count showing that its squarefree part has fewer distinct negative roots than its degree. This handles repeated real roots without mistaking them for failures."
  },
  {
    "idea": "Test affine geometry completed at infinity over a proper subfield: retain all points outside W in PG(5,Q), but only the F_q-rational points in the coordinate hyperplane W, with Q=q^m and m≥2.",
    "why": "For fixed q, the leading term is Q¹⁵(1+x)⁵. This gives another explicit collision at −1, now with just 12 flat types and a quadratic gamma polynomial.",
    "compute": "Use interior types I_i, 0≤i≤5, and exterior types O_i, 1≤i≤6. For j>i and d=j−i, upward counts for I→I, I→O, O→O, O→I are [5−i choose d]_q, [6−i choose d]_Q−[5−i choose d]_Q, [6−i choose d]_Q, and 0. Compute proper-rank flags from I_0 and apply the flag test. If G=g₀+g₁y+g₂y², then D=g₁²−4g₀g₂ has degree at most 30 in Q at fixed q.",
    "progress_signal": "Isolate the negative intervals of D(Q) and intersect them with {q^m:m≥2}. A hit gives (q,m,G,D<0); no hit rules out every extension degree for that q."
  },
  {
    "idea": "Search the rank-6 and rank-7 four-block matroids with five hyperplane pairs and one spanning pair. Start with the cheaper rank-6 interpolation.",
    "why": "These families change flag multiplicities asymmetrically rather than varying a field size. The exceptional pair gives a structural reason to test unequal block sizes, and the rank-6 search needs only 25 evaluations to recover its entire gamma polynomial.",
    "compute": "For r=6 or 7, give the empty set of blocks value 0, singletons r−3, ordinary pairs r−1, the pair {3,4} value r, and larger sets r. For blocks B_i use rank(X)=min_J(p(J)+|X∖⋃_{i∈J}B_i|). Encode each block by a count below r−3 or a whole-block symbol; retain types for which adding a point in any unfinished block raises rank. Count upward type chains by binomial choices for unfinished blocks. At rank 6 use sizes (n,n,m,m): the gamma coefficients have bidegree at most (4,4), so use {3,…,7}². At rank 7 use independent sizes: degree at most 3 per block gives the grid {4,…,7}⁴.",
    "progress_signal": "Test the interpolated quadratic or cubic at admissible integer sizes. Report the sizes, exact G, and a negative discriminant of its actual degree. A negative value between integer sizes does not count."
  },
  {
    "idea": "Merge the projective parallel connections and 2-sums into one search, keeping deletion of the shared point as an explicit switch.",
    "why": "Two independently variable field sizes control the two wings. Deleting the shared point changes the flag calculation by removing just one type. Even the mixed-characteristic PG(3,2) and PG(3,3^m) series needs only 31 surviving types.",
    "compute": "Join projective geometries of vector dimensions (3,4) or (4,4) and delete the common point p; also test (3,5) retaining p. Types (ε,i,j) record dimensions and whether both subspaces contain p (+) or both avoid it (−); rank is i+j−1 for + and i+j for −. On deletion omit (+,1,1). Count lower flats by multiplying one factor per wing. Over field size t, for lower dimension h and upper dimension k, the factors for (−,−), (−,+), (+,+), (+,−) are [k choose h]_t, t^h[k−1 choose h]_t, [k−1 choose h−1]_t, and 0. Apply the flag test on the original lattice.",
    "progress_signal": "Start with the univariate (4,4) slice (2,3^m), then fix one field size and isolate discriminant signs in the other. Require an admissible pair of prime powers, the keep/delete choice, and an exact negative quadratic or cubic discriminant."
  },
  {
    "idea": "Merge the parallel affine slices and projective direction pencil. Project F_q⁷ onto F_q² and retain points projecting onto one of m marked lines, for prime q and 2≤m≤q+1.",
    "why": "The affine slices are the finite-slope construction of the same search. A flag can first enter a marked quotient line only once, so the gamma polynomial is affine in m; testing only the two endpoints could still miss a failure.",
    "compute": "Use a bottom element and nonempty types (k,l), where k is kernel-intersection dimension and l∈{1,2} is projection dimension. Inside (K,L), the number of (k,l)-flats is [K choose k]_q q^((K−k)l), multiplied by m exactly when (l,L)=(1,2). Each flat contains the bottom once. Count flags downwards from (5,2) using rank k+l. At fixed q, evaluations at m=2,3 determine the exact cubic G for all m.",
    "progress_signal": "Isolate the negative intervals of disc(G), of degree at most four in m, and intersect with the integers in [2,q+1]. Report q,m,G and the discriminant, not a numerically estimated root collision."
  },
  {
    "idea": "Test rank-7 truncations of PG(n−1,q) with all points of a codimension-c flat removed, for n≥7 and 1≤c<n.",
    "why": "Only the smallest member of a proper flag must be checked against the deleted subspace. This makes an entire ambient-dimension slice cheaper to decide than enumerating even one large lattice.",
    "compute": "For T={t₁<⋯<t_k}⊆[6], use f(T)=([n choose t₁]_q−[n−c choose t₁]_q)∏_{i=2}^k[n−tᵢ₋₁ choose tᵢ−tᵢ₋₁]_q, with f(∅)=1. Apply the flag test. At fixed q,c, each nonempty flag count has degree at most max(T) in z=qⁿ, so the cubic discriminant has degree at most 24 in z.",
    "progress_signal": "Intersect its negative intervals with powers qⁿ satisfying n≥7 and n>c. One such power and its exact cubic certify failure; otherwise the whole (q,c) slice is excluded."
  },
  {
    "idea": "Search complete bipartite graphic matroids M(K_{p,q}), including thin graphs with p=2 as well as balanced graphs.",
    "why": "This has an exact positive control: K_{3,3} gives G(y)=31+357y+175y² with discriminant 105749>0, so it supports the conjecture rather than refuting it. Increasing q at fixed p raises the rank while keeping the quotient-state count linear in q.",
    "compute": "A quotient state (a,b,c) is K_{a,b} joined to c universal clique vertices. Count coarsenings to (i,j,k) by choosing i,j side singletons and partitioning the rest into k unlabeled blocks, each meeting both sides or containing a clique vertex. Call this count N. With s=a+b+c and d=s−i−j−k, compute H(a,b,c)=(−x)^(s−1)−Σ_{d>0}N(−1)^d(1+x+⋯+x^d)H(i,j,k), starting with 1 on one vertex. The target is H(p,q,0).",
    "progress_signal": "Reproduce the K_{3,3} polynomial before extending the search. For a failing pair, give p,q,H and the Sturm variations at −∞ and 0 for H/gcd(H,H′); their difference must be smaller than its degree."
  },
  {
    "idea": "Compare two rank-6 projective constructions with a shared two-dimensional core C: omit the core and mark directions in each wing, or retain it and truncate two full wings.",
    "why": "The same lift count tests two distinct sources of asymmetry. The cheapest target is the omitted-core case with 2 marked directions in one wing and q+1 in the other: just 25 types and one univariate discriminant.",
    "compute": "In C⊕U⊕V, take points in the two wings C⊕U and C⊕V. With the core omitted, use dim U=dim V=2 and retain lifts of marked lines. With it retained, use dim U=dim V=m≥2, all wing points, and truncate to rank 6. Inside type (H,I,J), the number of lower types (h,i,j) is [H choose h]_q q^((H−h)(i+j)) times the two projected-subspace counts. These are Gaussian binomials for full wings; for marked wings they are 1 on admissible transitions except that dimension 2 down to 1 gives the marked count. Omit nonzero core-only types when the core is absent. Use proper ranks h+i+j≤5 for flags.",
    "progress_signal": "In the marked slice, isolate negative quadratic-discriminant intervals in q and check for primes. For full wings at fixed q, the discriminant has degree at most 10 in q^m; check negative intervals for admissible powers."
  },
  {
    "idea": "Search the five independently sized lines with nested truncations: A=T₃(L₁⊕L₂), B=T₅(L₃⊕L₄⊕L₅), M=T₇(A⊕B), where Lᵢ=U₂,ₙᵢ and nᵢ≥3.",
    "why": "The two branch caps and the final truncation change which flags survive. Five line sizes can vary independently, yet only 32 evaluations are needed to recover the cubic for every size vector.",
    "compute": "A branch state is a vector of line ranks 0,1,2 with sum below its cap, or a saturated top of rank equal to the cap. Count chains of branch-state pairs of total proper rank below 7. Weight each chain by nᵢ once for every line i whose singleton state appears, regardless of how long it persists. Apply the flag test and interpolate on {3,4}⁵: each gamma coefficient is affine in each nᵢ separately.",
    "progress_signal": "Search unequal integer sizes using the interpolated G; fixing four sizes leaves a discriminant of degree at most four in the fifth. A witness is a size vector, its cubic, and its negative discriminant."
  },
  {
    "idea": "Test rank-6 truncations of n concurrent lines with their common point deleted: use the vectors eᵢ+j e₀ for 1≤i≤n, 1≤j≤m, with n≥6 and m≥3.",
    "why": "This is a low-cost two-parameter search. A flag can switch from choosing individual points to containing whole lines, but cannot switch back.",
    "compute": "A_a chooses one point on each of a lines and has rank a; B_a contains all points on a lines and has rank a+1, with a≥1. For C=binom(n−a,b−a), upward counts A_a→A_b, A_a→B_b, B_a→B_b, B_a→A_b are C m^(b−a), C, C, 0 on admissible increasing-rank steps. Count proper flags from A_0. The quadratic gamma coefficients have degree at most five in each parameter, so a 6-by-6 grid determines them exactly.",
    "progress_signal": "On fixed-n or fixed-m slices, isolate the negative intervals of g₁²−4g₀g₂ and check for admissible integers. A slice without such an integer is an exact exclusion, not just a failed grid search."
  },
  {
    "idea": "Slide a diagonal pencil across five coordinate pencils in rank 6: take normals to zᵢ=a t for 1≤a≤nᵢ and to Σzᵢ=a t for b<a≤b+n₆, with all widths at least 2.",
    "why": "At fixed widths the shift changes just one incidence statistic: the number R of sixfold affine intersections. The discriminant is at most quadratic in R, but only R values realized by integer shifts are relevant.",
    "compute": "Compute R by summing coefficients of ∏_{i=1}^5(z+⋯+z^nᵢ) at degrees b+1 through b+n₆. For 1≤|I|≤4 the intersections fixing levels in pencils I have population p(I)=∏_{i∈I}nᵢ; the corresponding intersections at infinity have population one. Exact five-pencil affine points have population p(I)−R for each five-set I, and six-pencil points have population R. Count flags by containment of these intersections, ranked by codimension to obtain the original flat-lattice ranks. Only affine-point populations depend on R, so each quadratic gamma coefficient is affine in R.",
    "progress_signal": "For fixed widths, compare the negative-discriminant intervals in R with the exactly computed shift counts; all shifts outside the finite overlap range give R=0. Report the widths and an actual shift b, not merely a formal value of R."
  },
  {
    "idea": "Test rank-7 truncations of the graphic matroid of the hexagon a-u-b-v-c-w-a with n≥3 additional independent vertices each adjacent to a,b,c.",
    "why": "This costs more up front than the type recurrences, but one finite connected-partition computation decides the entire infinite family. A proper rank-k flat has at most k hubs in nonsingleton blocks.",
    "compute": "For each nonempty T⊆[6] and 0≤j≤6, count connected-partition refinement chains at ranks T on the graph with j labeled hubs, requiring every hub to be nonsingleton in the last partition. If this count is b(T,j), then f(T)=Σ_j binom(n,j)b(T,j): the active hubs are chosen exactly once. Use f(∅)=1 and apply the flag test. No graph larger than 12 vertices is needed.",
    "progress_signal": "The cubic discriminant has degree at most 24 in n. Isolate all its negative intervals and test for integers n≥3; this yields either an explicit graph and certificate or a family-wide exclusion."
  }
]
