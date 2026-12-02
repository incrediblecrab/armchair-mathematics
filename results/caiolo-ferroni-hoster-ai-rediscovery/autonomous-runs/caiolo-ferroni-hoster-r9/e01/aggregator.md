[
  {
    "idea": "Start with the union of two projective hyperplanes in PG(6,q) meeting in a five-dimensional vector space.",
    "why": "This is a one-parameter cubic test with only 24 flat types. As q grows, the normalized dual Chow polynomial tends to (1+x)^4(1+3x+x²). Four roots therefore approach −1; the finite-q discriminant tests how they split.",
    "compute": "A flat has type (a,i,j), where a is its dimension in the intersection and i,j indicate the two wings. Its rank is a+i+j. Below it, type (h,k,l) has multiplicity [a choose h]_q q^((a−h)(k+l)) for coordinatewise smaller types. Start at (5,1,1) and multiply these counts down prescribed ranks to get each flag count f(T), with f(∅)=1. For this and the flag searches below, use β(J)=Σ_{T⊆J}(−1)^(|J|−|T|)f(T) and G(z)=Σ_S β([r−1]∖S)z^|S| over nonconsecutive S⊆[r−2]. Theorem 4.9 gives H*=(1+x)^(r−1)G(x/(1+x)²). A direct check from the supplied kernel definitions is H*=A⁻¹B, where on a comparable interval of rank d, A_uv=(−1)^d(1+x+⋯+x^d) and B_uv=(−x)^d.",
    "progress_signal": "Isolate the negative-sign intervals of disc_z G as a polynomial in q. A prime power in one, reported with its integer cubic and negative discriminant, is a counterexample. An interval containing no prime power does not count."
  },
  {
    "idea": "Test PG(6,q) ⊕ U_{2,m}, with q a prime power and m≥3.",
    "why": "This merges the two projective-geometry-plus-line proposals. It also has a fourfold limiting root at −1, but the line size supplies an independent perturbation. The extra parameter costs little: every gamma coefficient is affine in m.",
    "compute": "Count flags downward from rank pair (7,2). Inside (i,j) the multiplicity of (a,b)≤(i,j) is [i choose a]_q times m if (j,b)=(2,1), and just [i choose a]_q otherwise. There are 24 types, and a chain selects at most one line atom. Compute the quartic G by the flag rule, then use signed subresultants to partition the m-axis at fixed q.",
    "progress_signal": "At an admissible pair, report G and the Sturm variations at −∞ and 0 of S=G/gcd(G,G′). A difference below deg S certifies nonreal roots because G has positive constant term and nonnegative coefficients. A nonnegative quartic discriminant alone does not clear a pair."
  },
  {
    "idea": "Use the same flag table for two rank-four projective geometries joined at a point: delete the point for rank seven, or keep it and truncate to rank six.",
    "why": "This merges the independent-order parallel-connection proposals, including the q versus q² and characteristic-two specializations. Deletion changes flags through a single atom; truncation instead discards an entire rank. The two tests cost almost the same but perturb different coefficients.",
    "compute": "For field orders q,p, use type (h,a,b), where h indicates the common point and the local dimensions are h+a,h+b. Its rank is h+a+b. Below it, type (g,c,d) has multiplicity [a choose c]_q[b choose d]_p q^((h−g)c)p^((h−g)d) for coordinatewise smaller types. Start at (1,3,3). For deletion omit precisely (1,0,0): every larger flat containing the point still spans it after deletion. For truncation use the original table but only internal ranks 1 through 5.",
    "progress_signal": "Test the cubic discriminant for deletion and the quadratic discriminant for truncation. Start on p=q², where each is univariate, then vary p independently. Report the operation as well as q,p,G and the negative discriminant."
  },
  {
    "idea": "Test balanced gain cycles against the unbalanced baseline of concurrent lines with their common point deleted.",
    "why": "At rank seven the offset can change many coatoms without changing any lower rank. The change in every flag count is affine in the number of balanced transversals, so one calculation tests all offsets rather than rebuilding the matroid for each.",
    "compute": "Use the seven classes of columns e_i−e_{i+1}+(j−s·1_{i=7})v, cyclically, with 0≤j<m. At s=−1 the proper flats are partial transversals of rank equal to their size and nonempty unions of whole classes of rank equal to their class count plus one. Count their chains by occupied classes, multiplying by the class size whenever a new transversal point is chosen. This baseline also tests the truncated concurrent-line proposal with sizes (m,m,m,n,n,n,n). For equal sizes and offset s, b=[y^s](1+⋯+y^(m−1))^7 transversals balance. Each replaces seven Boolean coatoms by one U_{6,7} coatom; no old coatom is replaced twice. For flags visiting rank 6, add b times the difference between the lower flag counts in that one new coatom and the seven old ones. Other flag counts are unchanged.",
    "progress_signal": "At fixed m the cubic discriminant has degree at most four in b. Intersect its negative intervals with the exact attainable coefficients b, not all integers between zero and the maximum. Report m,s,b and the resulting cubic."
  },
  {
    "idea": "Merge the projective deletion searches: delete one subspace, optionally truncate, or delete several hyperplanes from one pencil.",
    "why": "All three searches use the same simplification: only the smallest nonzero flat of a flag needs a survival test. The rank-seven Bose–Burton family is the untruncated single-subspace case; deleting a single hyperplane also overlaps the pencil case.",
    "compute": "Write C(n,j)=[n choose j]_q for ambient vector dimension n. For deletion of an s-space put N_j=C(n,j)−C(s,j). For deletion of m hyperplanes in one pencil put N_j=C(n,j)−mC(n−1,j)+(m−1)C(n−2,j), with 1≤m≤q−1. For nonempty T={t₁<⋯<t_k} below the retained rank, f(T)=N_{t₁}∏_{i=2}^k C(n−t_{i−1},t_i−t_{i−1}). Use rank seven for single-subspace deletion and start at rank six for the pencil.",
    "progress_signal": "For the rank-six pencil the quadratic gamma discriminant is at most quadratic in m: check its integer minimum on the allowed interval. For rank-seven single-subspace deletion, isolate the cubic discriminant in q at n=7, or in q^n at fixed q and codimension. Only admissible field orders and dimensions certify failure."
  },
  {
    "idea": "Enrich a plane of PG(5,q) with m generic points.",
    "why": "The unmodified geometry has five roots approaching −1. The perturbation is inexpensive to recover exactly: until a flag contains the whole plane, it can distinguish at most two new points.",
    "compute": "Use algebraically independent coordinates for the added points in the distinguished three-dimensional vector space W. Record the old span dimension a, its intersection dimension h with W, and the number j<3−h of selected new points; when h=3 all new points are forced. For old dimensions (a,h)→(b,k), set d=b−a−k+h. The extension count is q^((3−k)d)[3−h choose k−h]_q[3−a+h choose d]_q. Multiply by binom(m−j,j′−j) when the target still selects individual new points. Compute G at m=0,1,2 and interpolate each coefficient in 1,m,binom(m,2).",
    "progress_signal": "At fixed q the rank-six discriminant G₁²−4G₀G₂ has degree at most four in m. Isolate its negative intervals and test for a nonnegative integer; report that m, q and the three exact coefficients."
  },
  {
    "idea": "Test rank-six affine geometry over F_q completed at infinity only by PG(4,s), where q=s^m and m≥2.",
    "why": "This perturbs flags at infinity while leaving every upper interval above an affine point unchanged. It has a fivefold limiting root at −1 and needs only a 12-type triangular solve.",
    "compute": "Use infinity types I_i of rank 0≤i≤5 and affine types O_j of rank 1≤j≤6. The upper multiplicities Z are [5−i choose j−i]_s for I_i→I_j, q^(6−j)[5−i choose j−1−i]_q for I_i→O_j, and [6−i choose j−i]_q for O_i→O_j. Multiply the rank-jump entries of A and B in item 1 by Z and solve AH=B through degree two. For h_i=[x^i]H_{I₀,O₆}, the gamma coefficients are h₀, h₁−5h₀, h₂−3h₁+5h₀.",
    "progress_signal": "At fixed prime power s, isolate the negative intervals of the quadratic gamma discriminant as a polynomial in q. Intersect them with the powers s²,s³,…; a negative value at an unrelated prime power is not a certificate."
  },
  {
    "idea": "Use one block-flag computation for truncated direct sums and nested truncations.",
    "why": "The cheapest rank-six target is Tr₆(U_{2,m} ⊕ U_{2,n}^{⊕k}): varying the distinguished line size changes flags affinely. The same computation covers equal lines at higher rank, two projective factors, a projective hyperplane with generic points, and the rank-seven nested-cap proposal.",
    "compute": "Count flags downward by block ranks. Inside a rank-j flat of U_{d,b}, a lower rank i<j has multiplicity binom(j,i) if j<d and binom(b,i) if j=d. For a projective block use [j choose i]_q; equal ranks contribute one. Multiply across blocks, grouping identical lines by their numbers empty, singleton and full. A global truncation keeps just the old proper types below its cap. For Tr₇(Tr₄(U_{2,a}⊕U_{3,b})⊕U_{4,c}), the inner pair must have rank sum below four or be the whole pair; apply the outer cap using the truncated inner rank. The gamma coefficients have parameter degrees at most (1,2,3), so a 2×3×4 interpolation grid suffices.",
    "progress_signal": "For distinguished lines solve the quadratic discriminant inequality over every integer m≥3 at fixed k,n. For nested caps test the interpolated cubic's discriminant. A control for Tr₆(PG(3,2)⊕PG(3,2)) is Δ=24675297088>0; it clears that member only."
  },
  {
    "idea": "Search the rank-eight free expansions of the doubled Vámos polymatroid.",
    "why": "This tests a different structure from the projective and graphic families: contracting one block leaves only rank-two blocks, whereas contracting another leaves a spanning rank-four block. The price is a larger but bounded table of at most 625 types.",
    "compute": "Take block sizes (m,m,n,n), m,n≥4. Set p(∅)=0, singleton values 4, pair values 6 except p(CD)=8, and larger values 8. Use r(X)=min_S(p(S)+|X outside the union of S|). Enumerate count vectors with entries 0,1,2,3 or full; retain a vector exactly when adding one point in any incomplete block raises rank. Below a fixed flat vector v, the multiplicity of flat vector u≤v is ∏ᵢ binom(vᵢ,uᵢ). This gives all flag counts without computing Möbius numbers separately.",
    "progress_signal": "Extract G of degree at most three. At fixed m, isolate negative intervals of its discriminant in n, checking the actual degree on specialization. An integer pair, its gamma polynomial and a negative quadratic or cubic discriminant certify failure."
  },
  {
    "idea": "Test rank-six truncations of m affine planes with a common two-dimensional direction space.",
    "why": "Increasing the common direction space of a flat enlarges every occupied fiber at once, unlike adding another fiber. These two changes have independently variable multiplicities and require few states.",
    "compute": "Take the columns (w,e_i) for w∈F_q² and 1≤i≤m, with q≥3 and m≥4. A nonempty proper type (k,j) has k occupied fibers, a j-dimensional direction space, and rank k+j≤5. From (k,j) to (l,h) the extension count is binom(m−k,l−k)[2−j choose h−j]_q q^((2−h)(l−k)) for l≥k,h≥j. Start at (0,0), exclude other states with zero occupied fibers, and sum over type paths at the requested ranks.",
    "progress_signal": "Compute the rank-six gamma discriminant and isolate its negative intervals in m at fixed q. Its degree in m is at most ten, so this also tests the unbounded tail. Report m,q,G and the exact negative value."
  },
  {
    "idea": "Search mixed theta graphic matroids, using K_{2,n} as the all-length-two specialization.",
    "why": "Paths of lengths two and three let the contributions from flats that identify the poles vary separately from those that keep them apart. Unlike a fixed-rank discriminant search, this also tests growing rank. The known K_{2,4} calculation supplies a positive control.",
    "compute": "Use a length-two paths and b length-three paths. Group flats by their simplified contractions. With poles separate, a path of length L retaining j=1,…,L edges has binom(L,j) choices; collapse parallel direct pole edges to one. With poles identified, retain zero or at least two edges per path, requiring a fully contracted path unless a direct pole edge is contracted. Two surviving edges simplify to a bridge and three to a triangle, so the remaining states are sums of bridges and triangles. With these multiplicities solve Σ_F(−1)^d(1+x+⋯+x^d)H*(M/F)=(−x)^rk(M), d=rk F, starting at rank zero.",
    "progress_signal": "Recover G=15+201z+109z² and Δ=33861>0 for K_{2,4}. For mixed lengths, report a,b,H* and a square-free Sturm count below the square-free degree, not a numerical root plot."
  },
  {
    "idea": "Test rank-six truncations of M(K_{m,n}), prioritizing unbalanced part sizes.",
    "why": "Tree blocks and four-cycle blocks contribute different lower intervals. Varying the part sizes changes their relative frequencies. This ranks below the other block searches because it requires enumerating connected refinements, though only on boundedly many vertices.",
    "compute": "A proper flat type has t_ab nonsingleton blocks with a,b≥1 vertices on the two sides and rank k=Σ(a+b−1)t_ab≤5. Put A=Σa t_ab and B=Σb t_ab. Its multiplicity is (m)_A(n)_B/∏[(a!b!)^t_ab t_ab!], using falling factorials. Group each nonempty flag by its largest flat, then count lower flags by refining that flat's blocks into singletons or blocks meeting both sides. At most ten nonsingleton-block vertices are involved, independent of m,n.",
    "progress_signal": "Compute the quadratic gamma discriminant as a polynomial in m,n. At fixed m, isolate its negative intervals in n and enforce m,n≥2 and 6<m+n−1. A feasible integer pair and its negative discriminant settle that instance."
  }
]
