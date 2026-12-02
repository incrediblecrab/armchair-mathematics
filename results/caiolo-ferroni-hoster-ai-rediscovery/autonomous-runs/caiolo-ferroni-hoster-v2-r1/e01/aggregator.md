[
  {
    "idea": "Search rank-6 and rank-7 projective geometries with one flat deleted, and projective hyperplane pencils with their common flat removed.",
    "why": "Best first search: only the smallest flat in a flag feels the deletion. At rank 6, at most four pencil sizes per prime suffice to decide the entire pencil family for that prime.",
    "compute": "Write B(n,j) for the Gaussian binomial at q. Deleting the points of a d-space in F_q^n gives W_j=B(n,j)-B(d,j) surviving j-spaces. For a pencil in F_p^n retaining m of p+1 directions and omitting the common (n-2)-space, W_j=B(n,j)-(p+1-m)B(n-1,j)+(p-m)B(n-2,j), evaluated at p. For either construction, truncate to rank r and compute α({t1<...<tk})=W_t1 ∏ B(n-ti,t(i+1)-ti), with α(∅)=1. Here and below the exact flag test is β(D)=Σ_{T⊆D}(-1)^(|D|-|T|)α(T); by Theorem 4.9, G(z)=Σ_S β([r-1] minus S)z^|S| over S⊆[r-2] with no consecutive entries, and H*(x)=(1+x)^(r-1)G(x/(1+x)^2).",
    "progress_signal": "Report parameters, G, and an exact negative discriminant. For a quadratic or cubic G this certifies failure; its nonnegative coefficients and positive constant ensure that real roots lift to negative real roots of H*. For rank-6 pencils the discriminant is at most quadratic in m: test 2, p+1, and the integers bracketing any interior minimum. For one deleted flat, fixing q and n-d gives discriminant degree at most 10 or 24 in q^n at ranks 6 or 7, respectively; isolate negative intervals and test admissible powers."
  },
  {
    "idea": "Thicken one line of PG(r-1,q) by m generic points, starting at rank 6.",
    "why": "The unmodified normalized polynomial tends to (1+x)^(r-1) as q grows. This tests a perturbation of a multiple-root limit, and the polynomial is affine in the number of added points.",
    "compute": "On D=span(e1,e2) add [e1+t_i e2] with algebraically independent t_i. Use types P_b for rational b-spaces not containing D, C_b for those containing D, and T_b for a rational b-space disjoint from D plus one added point, of rank b+1. Count flags downward from C_r. P_b has B(b,j) subflats of type P_j; T_b has B(b,j) each of P_j and T_j. Inside C_b the counts of P_j, C_j, T_j are B(b,j)-B(b-2,j-2), B(b-2,j-2), and m q^(2j)B(b-2,j), respectively. A flag can enter type T from type C only once.",
    "progress_signal": "At rank 6, compute G at m=0 and 1 to recover it for every m. For each q, isolate the negative intervals of disc(G) in m and check for an integer m≥1. Two evaluations suffice for the coefficients of G, not for the discriminant itself."
  },
  {
    "idea": "Test rank-6 truncations of thickened thagomizers using flag counts rather than KL recursions.",
    "why": "Two distinct types of flats have very different multiplicities, yet 36 small evaluations recover the gamma coefficients for every parameter pair.",
    "compute": "Take e0 and e_i+a e0 for 1≤i≤n, 0≤a<q over Q, with n≥5 and integer q≥2. A proper flat either selects one point on each of j legs or contains e0 and k whole legs, of rank k+1. Below a flat of the first type the counts are Boolean. Below a flat with k whole legs there are binom(k,i)q^i avoiding flats of rank i and binom(k,i) containing flats with i whole legs. Start from the parent top with n legs and count flags through ranks 1 to 5. Along a flag the q^i factor occurs at most once, so each coefficient of G has degree at most five in each of n and q.",
    "progress_signal": "Interpolate G on n=5,...,10 and q=2,...,7. For fixed q, exact sign isolation of its quadratic's discriminant in n tests the entire integer tail. A negative value, its pair (n,q), and G are the certificate."
  },
  {
    "idea": "Search the rank-7 and doubled rank-8 four-block matroids with one exceptional pair.",
    "why": "These test asymmetric flat incidences absent from the projective families. The exceptional pair is a hyperplane at rank 7 and spans at rank 8. Block-size symmetry keeps even the rank-8 search below 626 flat profiles.",
    "compute": "For r=7 or 8 put s=r-4. Set f(∅)=0, f(singleton)=s, f(pair)=r-2 except f({3,4})=2s, and f=r on larger sets. The integral polymatroid expansion has rank R(u)=min_J(f(J)+Σ_{i∉J}u_i). Keep profiles u_i∈{0,...,s-1,n_i} for which every available one-point increment raises R. Below profile v the number of u-flats is ∏binom(v_i,u_i). Use these counts for flags. Each block contributes degree at most s-1 in n_i: a descending flag leaves a whole block for a proper subset at most once.",
    "progress_signal": "At rank 8 first test sizes (m,m,m²,m²): m=4,...,22 recovers the cubic G coefficientwise, and Sturm isolation of disc(G) tests every integer m≥4. The full (a,a,b,b) family needs only the grid {4,...,10}². At rank 7, {4,5,6}⁴ recovers G for four independent sizes. Report an integer tuple with its cubic and negative discriminant."
  },
  {
    "idea": "Test truncated direct sums: PG(5,q) plus m free elements at rank 6; two rank-4 projective geometries or two rank-4 uniform matroids at rank 7.",
    "why": "Truncation changes the top interval while leaving all proper flats as products. Each search uses at most 22 proper-flat types; the uniform-factor construction is not itself a uniform matroid.",
    "compute": "Count flags downward from the parent top through dimension pairs (i,j) with i+j<r. Transition counts multiply across factors. For projective factors use Gaussian binomials; for free factors use ordinary binomials. In U(4,a), below a proper k-flat use binom(k,i), and below the whole block use binom(a,i) for i<4 and 1 for the whole block. Apply the flag test to rank 6 for PG(5,q)⊕U(m,m), and rank 7 for PG(3,q)⊕PG(3,s) or U(4,a)⊕U(4,b).",
    "progress_signal": "For fixed q in the free-element family, disc(G) has degree at most 10 in m, so test all m≥5 by sign isolation. For the two rank-7 families, isolate negative intervals in one parameter at fixed other parameter; require a prime power for a projective factor or an integer ≥5 for a uniform factor."
  },
  {
    "idea": "Glue projective geometries at a point: test the rank-6 and rank-7 two-sums, and the rank-6 truncation of three planes joined at that point.",
    "why": "A flag can lose the common point at different ranks, with that transition weighted separately by each field size. One flag computation covers all three constructions without a deletion correction formula.",
    "compute": "Use parallel connections of vector ranks (3,4) or (4,4) and delete the common point p for the two-sums. For three planes use ranks (3,3,3), retain p, and truncate to rank 6. Encode a flat by (e;u_i), where e indicates containment of p and u_i is local dimension minus e. Its rank is e+Σu_i. The number of subflats (f;v_i) is ∏ B_qi(u_i,v_i) q_i^((e-f)v_i) for f≤e and v_i≤u_i. For the two-sums omit the singleton p: every larger flat containing p still spans it after deletion because it contains a projective line through p.",
    "progress_signal": "At most 54 types give G symbolically. Fix all but one field size and isolate the negative-discriminant intervals in the last one. Only an interval containing an actual prime power yields a witness."
  },
  {
    "idea": "Enlarge three consecutive triangle lines of the rank-7 wheel by m, m², and m generic points.",
    "why": "The fastest-growing line meets its neighbors at distinct spokes. This tests intersecting-line effects with just eight corner matroids, although their exact flat enumerations cost more than the Gaussian-binomial searches.",
    "compute": "Use spokes e_i and rim columns e_i-e_(i+1) cyclically on seven indices. On lines i=1,2,3 add columns e_i+t_ij e_(i+1) with algebraically independent parameters. Enumerate flats at the eight corners of {0,1}³ by exact minor tests over the rational function field. Flag counts are separately affine in the three multiplicities: before a flag contains an entire enlarged line it can single out at most one generic point on that line; after that, all its points are present. Interpolate G multilinearly and substitute (m,m²,m).",
    "progress_signal": "The cubic coefficients have degree at most four in m, hence disc(G) has degree at most 16. Exact root isolation either identifies a witnessing integer m≥0 or clears the entire family, including its unbounded tail."
  },
  {
    "idea": "Test untruncated products PG(2,q)⊕PG(b-1,s) for b=4,5, prioritizing unequal field sizes.",
    "why": "Only 20 or 24 states are needed. This is cheaper but less promising than truncation: for b=4 the normalized limiting gamma cubic as both field sizes grow is 1+11z+12z²+z³, with positive discriminant 7537.",
    "compute": "Set u=1/q, v=1/s and C_00=1. Theorem 4.1 grouped by penultimate flat gives C_ab=1+Σ B_u(a,i)B_v(b,j) C_ij (x+...+x^(d-1)), summing over i≤a, j≤b, d=a+b-i-j≥2. Here C_ab is H* divided by q^binom(a,2)s^binom(b,2), a positive factor. Extract the cubic G from C_34 or C_35.",
    "progress_signal": "For fixed s, isolate negative intervals of disc(G) in u and test reciprocals of prime powers, including the interval adjacent to zero. A negative rational discriminant at an admissible pair is exact; the positive joint limit does not clear unequal-field slices."
  },
  {
    "idea": "Continue the complete-graph cycle-matroid search at K_10; K_9 also passes exactly.",
    "why": "This is the cheapest higher-rank baseline, but the next previously proposed parameter gives further evidence for the conjecture rather than a counterexample.",
    "compute": "Let c(b,k) be an unsigned Stirling number of the first kind and L_d=x+...+x^(d-1). Set D_1=1 and D_b=Σ_{k=1}^{b-2}c(b,k)L_(b-k)D_k. Then H_n=Σ_k c(n,k)D_k by grouping partition-lattice chains by block count. Extract G_n with exponent n-2. At n=9 this gives G_9=40320+2055688z+10985234z²+7418160z³.",
    "progress_signal": "The signs of G_9 at -∞, -1, -1/10, and 0 are respectively −,+,−,+, certifying three negative roots. For n≥10 use Q=G_n/gcd(G_n,G_n′); an exact Sturm count on (-∞,0) below deg Q, together with n and G_n, would certify failure. No counterexample is established here."
  }
]
