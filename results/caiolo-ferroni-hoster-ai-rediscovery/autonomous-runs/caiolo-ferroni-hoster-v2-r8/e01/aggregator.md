[
  {
    "idea": "Rank-7 pencil restrictions: retain the projective points of F_q^7 projecting onto m chosen directions in F_q², excluding points with zero image, for 2 ≤ m ≤ q+1.",
    "why": "This merges the parallel affine layers, retained directions, and deleted pencil hyperplanes. It is the cheapest targeted collision test: at fixed m, four roots approach −1 as q grows, but the discriminant has degree at most four in m.",
    "compute": "Write G_q(d,j) for a Gaussian binomial and S_j=1+x+⋯+x^j. Set P_0=1 and P_d=(−x)^d−Σ_{j=1}^d (−1)^j G_q(d,j)S_j P_{d−j}. For the restriction, use the same sum at d=7, replacing G_q(7,j) by N_j=G_q(7,j)−G_q(5,j)−(q+1−m)(G_q(6,j)−G_q(5,j)). This works because every interval above a nonzero flat remains a full subspace lattice. Here and below extract Γ by H*(x)=(1+x)^(r−1)Γ(x/(1+x)²), with r the matroid rank.",
    "progress_signal": "For each q, isolate the negative intervals of disc(Γ) in m. An admissible integer m, its exact cubic Γ, and its negative discriminant certify failure; the limiting collision alone does not. If the degree drops, test the actual polynomial by Sturm."
  },
  {
    "idea": "Chorded 6-cycle gain matroids: on the edges of 1–2–3–4–5–6–1 plus 1–3, take all vectors e_i−ζ^a e_j for ζ a primitive m-th root, 0 ≤ a < m.",
    "why": "Eleven exact evaluations suffice to decide this entire infinite family. Rank six makes Γ quadratic, and the gain labels can be counted without doing arithmetic in cyclotomic fields.",
    "compute": "Encode an intersection subspace by its zero set Z and connected blocks on the remaining vertices; G[Z] must have no isolated vertex. For a fixed labelled subspace X, a superspace type Y requires Z_Y⊆Z_X and every Y-block to lie in Z_X or one X-block. Its multiplicity is m^Σ(|C|−1), summed over Y-blocks C inside Z_X. Multiply these counts along flags, using codimension as flat rank. The flag rule used here and below is β(D)=Σ_{T⊆D}(−1)^(|D|−|T|)f(T), where f(T) counts flags at ranks T, and Γ(z)=Σ_S β([r−1]∖S)z^|S| over nonconsecutive S⊆[r−2].",
    "progress_signal": "For Γ=g₀+g₁z+g₂z², interpolate D=g₁²−4g₀g₂ at m=2,…,12. Each vertex leaves Z once, so flag weights have degree at most five and deg D≤10. Exact sign isolation either yields an integer m≥2 with D(m)<0 or rules out every m."
  },
  {
    "idea": "Attach an (n+1)-point line to PG(5,q) by parallel connection at one point, for n≥2.",
    "why": "This is a second inexpensive perturbation of a quadruple limiting root at −1. Unlike the pencil restriction, its line-size parameter is unbounded even at fixed q.",
    "compute": "Use the full-subspace polynomials P_j from the first entry. The deletion recurrence gives H*=n(1+x)P₆+xΣ_{j=1}^5 (n q^j G_q(5,j)+G_q(5,j−1))P_jP_{6−j}. Extract the rank-7 cubic Γ. Its coefficients are affine in n, so its discriminant is at most quartic in n.",
    "progress_signal": "At each prime power q, one Sturm isolation decides all integer n≥2, including the tail. Report q,n,Γ and disc(Γ)<0 for any hit."
  },
  {
    "idea": "Truncate PG(4,q) ⊕ PG(2,s) to rank six, with independently chosen prime powers q and s.",
    "why": "Only 18 proper flat types and a quadratic Γ are needed. Terms q¹⁰s² and q⁹s³ in the characteristic coefficient feeding the truncated top exchange dominance at s=q, giving a concrete region to prioritize.",
    "compute": "A proper flat has type (i,j), with i≤5, j≤3 and i+j≤5. From a fixed such flat the multiplicity of extensions to (a,b) is G_q(5−i,a−i)G_s(3−j,b−j). Starting at (0,0), compute the rank-selected flag counts and apply the flag rule. Form D(q,s)=g₁²−4g₀g₂.",
    "progress_signal": "Test both sides of s=q, then isolate D(q,s)<0 in s for fixed q. A negative interval counts only if it contains a prime power s; report the pair and exact quadratic."
  },
  {
    "idea": "Rank-8 doubled Vámos pattern on blocks A,B of size a and C,D of size b, for a,b≥4.",
    "why": "Five block pairs have rank six while CD spans. This tests a different incidence pattern from geometries and their gluings, and a 7-by-7 grid determines the entire two-parameter gamma polynomial.",
    "compute": "Set c(∅)=0, c(singleton)=4, c(pair)=6 except c(CD)=8, and c=8 on larger sets. For block counts u use rank min_I(c(I)+Σ_{i∉I}u_i). With block sizes n=(a,a,b,b), enumerate profiles u_i∈{0,1,2,3,n_i}; retain those where adding a point in any nonfull block raises rank. Extension multiplicities to v≥u are ∏ binom(n_i−u_i,v_i−u_i). Count flags and interpolate the coefficients of Γ, not its discriminant, on {4,…,10}²: a flag selects at most three individual points per block before taking it whole.",
    "progress_signal": "Form the cubic discriminant after interpolation. At fixed a, isolate its negative intervals in b; an integer pair, its interpolated Γ and a negative integer discriminant are an exact certificate."
  },
  {
    "idea": "Rank-7 truncations of PG(A−1,q) ⊕ U_{n,n}, merging A=6 with n≥7 and the free extensions A=7 with n≥1.",
    "why": "The two proposals use the same 28 proper flat profiles. For A=6 there is a specific crossover at n of order q³; for A=7 the unextended large-q limit has six coincident roots at −1.",
    "compute": "A proper type (i,j) has rank i+j≤6 and multiplicity G_q(A,i)binom(n,j). Below a fixed type (i,j), the multiplicity of (a,b) is G_q(i,a)binom(j,b). Count flags downwards and apply the flag rule. At fixed q each gamma coefficient has degree at most six in n, since the largest proper flat in a flag contains at most six new points.",
    "progress_signal": "Isolate the negative intervals of the cubic discriminant, of degree at most 24 in n. This decides every admissible n at the chosen A,q rather than just a window near the crossover."
  },
  {
    "idea": "Complete graphic matroids M(K_n), starting at n=9.",
    "why": "This is the cheapest increasing-rank search: block counts replace the entire partition lattice. K₈ is already a useful exact control, not a candidate: its gamma polynomial is 14(360+10537z+29766z²+6120z³), with alternating signs at −5, −1, −1/10 and 0.",
    "compute": "Let c(a,b) be an unsigned Stirling number of the first kind and L_d=x+⋯+x^(d−1). Set T₁=1, T_a=Σ_{b=1}^{a−2}c(a,b)L_{a−b}T_b for a≥2, and H_n=Σ_{a=1}^n c(n,a)T_a. The factor c(a,b) sums interval Möbius magnitudes over b-block coarsenings. Sliding coefficient sums give all H_n through N in O(N³) integer operations.",
    "progress_signal": "For the square-free part Q of Γ_n, report n, Γ_n and Sturm endpoint signs if V_Q(−∞)−V_Q(0)<deg Q. A zero deficit rules out that n, not larger ranks."
  },
  {
    "idea": "Rank-7 gluings of two projective geometries at a point: delete the shared point from the parallel connection of two PG(3)'s, or truncate the parallel connection of two PG(4)'s.",
    "why": "One type-count computation serves both constructions. Deleting the point changes the bottom of the lattice; truncating changes the top. Unequal field sizes tune the two sides independently.",
    "compute": "Use type (e,a,b), with e indicating containment of the point and a,b the dimensions modulo it; rank is e+a+b. Below this type the multiplicity of (h,i,j)≤(e,a,b) is G_q(a,i)G_s(b,j)q^((e−h)i)s^((e−h)j). For the PG(3) pair omit (1,0,0) and use top (1,3,3). For the PG(4) pair retain proper ranks ≤6 and use (1,4,4) only to count the proper flats below the new top. Apply the flag rule.",
    "progress_signal": "Test disc(Γ)<0 on unequal-field slices, for example s=q^k. Require actual prime powers for the deletion construction and powers of two for the proposed common-field truncation construction."
  },
  {
    "idea": "Rank-7 truncations of two sizes of lines through one tip: n arms with p non-tip points and m arms with q non-tip points, n,m≥6 and 2≤p<q.",
    "why": "Four unrestricted integer parameters offer more variation than field-size searches, while the lattice still compresses to 50 types. The tradeoff is the cost of a multidimensional search.",
    "compute": "Represent arm i by e_i+j e₀ for j from 1 to its size, with tip e₀. A tip-free type A_ij selects one point on each occupied arm; a tip-containing type C_ij takes those arms whole. Their ranks are i+j and 1+i+j. For subtypes with k,l occupied arms set B=binom(i,k)binom(j,l). Same-class downward counts are B, and the count of A_kl below C_ij is Bp^kq^l. Use C_nm for counts below the truncated top. Count flags at proper ranks ≤6 and extract Γ.",
    "progress_signal": "Fix three parameters and isolate the cubic discriminant in the fourth. Report an admissible tuple with its exact Γ and negative discriminant, not merely a failure at noninteger arm sizes."
  },
  {
    "idea": "Two copies of PG(m+1,q) meeting in a projective line, starting at m=2.",
    "why": "A common line produces interval types absent from point gluings: rank-two types in the opposite lattice can have either 2 or q+1 atoms. The first case needs only 27 states and a univariate quadratic-discriminant test.",
    "compute": "Take all projective points in C⊕A or C⊕B, with dimensions 2,m,m respectively. In the annihilator description let t=(i,j,d) record the two kernel dimensions and the common image dimension in C*. For s=(u,v,e)≤t put N(t,s)=G_q(d,e)G_q(i,u)G_q(j,v)q^(e(i−u+j−v)). These count superspaces in the original flat order when moving from t to s. With |t|=i+j+d, compute h_t=(−x)^|t|−Σ_{s<t}N(t,s)(−1)^(|t|−|s|)S_{|t|−|s|}h_s. Then h_(m,m,2) is H* of the matroid, not of its opposite lattice.",
    "progress_signal": "At m=2 isolate g₁²−4g₀g₂ in q and check negative intervals for prime powers. For larger m use the square-free Sturm deficit rather than a discriminant sign alone."
  },
  {
    "idea": "Rank-7 truncations of small-block direct sums: two PG(2,q)'s plus a truncated pair of long lines, or two U_{4,m}'s plus k copies of U_{2,n}.",
    "why": "Both searches reduce to multiplying block flag counts. They vary local point-line incidences or block capacities without mistaking nested-set face counts for the flags required by the dual Chow polynomial.",
    "compute": "For each queried rank set T⊆[6], sum over weakly increasing block-rank rows whose column sums are T, multiplying row flag counts. For a rank-three block the row weight is 1, points, lines, or incidences according to which of ranks 1,2 occur. Those three counts are (q²+q+1,q²+q+1,(q+1)(q²+q+1)) for a plane and (2n,n²+2,2n²+2n) for the rank-3 truncation of two U_{2,n}'s. In U_{d,s} a step a→b<d has weight binom(s−a,b−a), and reaching d has weight 1. At most six repeated blocks can be active, so group them by binom(k,h), h≤6. Apply the flag rule.",
    "progress_signal": "Start with the two-parameter plane-and-lines family, n≥3. Then test k≥4, m≥5, n≥3 in the uniform-block family. A negative cubic discriminant at explicit block sizes decides the corresponding matroid."
  },
  {
    "idea": "Full projective geometries PG(r−1,q), increasing r≥5 first at q=2.",
    "why": "Dimension symmetry makes increasing rank cheap, but fixed-rank large-q searches are less promising: after rescaling, the limiting gamma polynomial is Σ_k binom(r−1−k,k)z^k, which has simple negative zeros. Thus sufficiently large q pass at each fixed r.",
    "compute": "Use the full-subspace recurrence P_d in the first entry, or equivalently the strict rank-d reduced kernel ∏_{i=1}^{d−1}(q^i x−1) in the defining incidence inverse. Extract Γ_r and use a Sturm count on its square-free part. To cover all q at one rank, isolate discriminant and leading-coefficient boundaries in 1/q∈(0,1/2], testing the boundaries separately.",
    "progress_signal": "An explicit r, prime power q, exact Γ_r and positive Sturm deficit certify failure. Agreement at small ranks and the large-q limit supports this family only; neither settles the conjecture."
  }
]
