[
  {
    "idea": "Start with PG(a−1,q) plus a uniform factor U_{b,N}, truncated to rank R. Use (a,b,R)=(6,2,7),(7,2,9),(8,2,10) with N≥3, and (6,N,6) with N≥1.",
    "why": "These proposals share one computation with at most 27 flat types. The line-factor cases have predicted multiple limiting roots at −1, giving a specific place to look for failure. Start with rank seven: its deciding polynomial is cubic rather than quartic.",
    "compute": "A proper flat has type (i,j) of rank i+j<R. The number Z_uv of extensions from (i,j) to (k,l) is the Gaussian binomial [a−i:k−i]_q times binom(N−j,l−j) if l<b, or times 1 if l=b. Add the unique top with Z_uT=1. For this and the extension matrices below, set W_uv=Z_uv(−1)^d(1+x+⋯+x^d) and Y_uv=Z_uv(−x)^d for rank gap d. The kernel and Chow inversions in the question give H*=(W⁻¹Y)_{0,T}.",
    "progress_signal": "For the line factor, H* is affine in N, so two sizes recover the entire line-size dependence at fixed q. For free points, prioritize N near q,q²,…,q⁵. Certify a finite witness with the specialized H* and a negative-axis Sturm count smaller than the degree of its squarefree part; the limiting collision alone does not count."
  },
  {
    "idea": "Search projective deletions by counting only the smallest flat of each flag: rank-six truncations of F_qⁿ with a codimension-c subspace deleted, rank-seven Bose–Burton deletions in F_q⁷, and deletion of k Vandermonde hyperplanes in F_p⁷.",
    "why": "No incidence matrix is needed. Once the smallest subspace is admissible, every extension is admissible. Start with the rank-seven single-subspace cases: for each deleted dimension s=2,…,5 one univariate sign calculation covers every prime power q.",
    "compute": "Write [a:b]_q for a Gaussian binomial, zero out of range. For one deleted s-space the number of admissible t-spaces is A_t=[n:t]_q−[s:t]_q. For hyperplanes with normals (1,i,…,i⁶), 0≤i<k<p, p prime ≥11, use A_t=Σ_{j=0}^{7−t}(−1)^j binom(k,j)[7−j:t]_p. Here k<p ensures the surviving points span each admissible subspace. For T={t₁<⋯<t_h}, multiply A_{t₁} by the successive Gaussian extension counts to get f(T), with f(∅)=1. Use the paper's flag transform: β(D)=Σ_{T⊆D}(−1)^{|D−T|}f(T), Γ(z)=Σ_S β([r−1]∖S)z^{|S|} over nonconsecutive S⊆[r−2]. Then H*=(1+x)^{r−1}Γ(x/(1+x)²).",
    "progress_signal": "A specialized quadratic or cubic Γ with negative discriminant certifies failure. In rank six, fixing q,c makes the discriminant degree at most 10 in qⁿ; for Vandermonde deletions, fixing p makes it degree at most 24 in k. Intersect negative intervals with admissible parameters."
  },
  {
    "idea": "Restrict PG(5,q) to k hyperplanes of one pencil, for prime q and 2≤k≤q+1.",
    "why": "This has the cheapest parameter sweep: 15 types, and the rank-six gamma discriminant is at most quadratic in k. Unlike deleting one flat, it changes an interval weight according to whether the flag crosses the pencil core in one step.",
    "compute": "Project F_q⁶ onto F_q² and retain the inverse images of the first k projective directions in slope order. A flat type (i,e) records its core and projection dimensions. For coordinatewise extensions to (j,f), use Z_uv=[4−i:j−i]_q q^{(4−j)(f−e)}, multiplied by k exactly for (e,f)=(0,1). Apply the W⁻¹Y formula above. If h_i=[x^i]H*, set D=(h₁−5h₀)²−4h₀(h₂−3h₁+5h₀).",
    "progress_signal": "Check h₀=(k−1)q¹⁴. Each flag enters projection dimension one at most once, so H* is affine in k. For each q, solve D<0 exactly and intersect with the integer interval [2,q+1]."
  },
  {
    "idea": "Glue two projective geometries at a point: first retain the point in PG(3,2) and PG(3,2^m), then test the two-sum PG(2,q) ⊕₂ PG(3,s) with the point deleted.",
    "why": "The retained-point case admits one degree-at-most-24 discriminant calculation for every m≥1. The deleted-point case then tests independently varying prime powers q,s with the same extension counts.",
    "compute": "Use type (e,i,j), where e indicates point containment and i,j are dimensions modulo the point; rank is e+i+j. Let a,b be the quotient dimensions and Q,S the field orders. For a coordinatewise extension to (f,I,J), use Z_uv=[a−i:I−i]_Q[b−j:J−j]_S(Q^{I−i}S^{J−j})^{1−f}. Use (a,b)=(3,3) or (2,3), respectively; in the two-sum omit only (1,0,0). Compute H* by W⁻¹Y and extract Γ.",
    "progress_signal": "Isolate the cubic discriminant's negative intervals in S and test powers of two for the retained-point family. For the two-sum, fix Q and test prime powers S against the quadratic gamma discriminant. Record the field orders, Γ and its negative discriminant."
  },
  {
    "idea": "Perturb U_{r,p} by declaring the first h zero-sum r-subsets modulo p to be circuit-hyperplanes, for prime p>r≥5.",
    "why": "This is the cheapest search beyond uniform matroids themselves, which Corollary 6.11 rules out. Distinct excluded sets cannot share r−1 elements, and their effects on H* add exactly.",
    "compute": "In lexicographic order take 1≤h≤binom(p,r)/p. With A_j the Eulerian polynomial, A₀=1, and L_d=x+⋯+x^{d−1}, compute P=binom(p−1,r−1)+Σ_{j=0}^{r−2}binom(p,j)binom(p−j−1,r−j−1)A_j L_{r−j}−hA_r. The correction follows because each circuit-hyperplane lowers |μ(F,top)| by one for every contained flat F of rank at most r−2.",
    "progress_signal": "At fixed r,p isolate discriminant crossings in h, checking admissible integer crossings separately. A witness is (r,p,h), P, and Sturm endpoint variations showing fewer negative roots than deg(P/gcd(P,P′))."
  },
  {
    "idea": "Delete the common projective line from the union of rank-four and rank-five projective flats over F_q.",
    "why": "The surviving sides are disjoint flats whose ranks sum to nine but whose join has rank seven. This tests a different intersection pattern from point gluing, while one symbolic calculation still covers all q.",
    "compute": "Write the ambient space as T⊕A⊕B of dimensions 2,2,3; retain the points of T⊕A and T⊕B outside T. Use type (d,i,j) for intersection dimension in T and projection dimensions in A,B. Omit (1,0,0),(2,0,0). For coordinatewise extension to (e,k,l), use Z_uv=[2−d:e−d]_q[2−i:k−i]_q[3−j:l−j]_q q^{(2−e)(k−i+l−j)}. Compute H* by W⁻¹Y on the 34 types.",
    "progress_signal": "Check H*(0)=q¹⁵−(q+1)q⁹+q⁴, then isolate the negative intervals of the cubic gamma discriminant in q. A prime power in one gives a witness; if none occurs, including after checking degree drops, the whole family is excluded."
  },
  {
    "idea": "Truncate U_{2,a}⊕U_{3,b}⊕U_{4,c} to rank seven, with a≥3, b≥4, c≥5.",
    "why": "Three different local rank caps change flag multiplicities independently. Despite having three parameters, the entire gamma cubic is recoverable from just 24 parameter triples.",
    "compute": "Use coordinatewise chains of block-rank triples of total rank below seven. In a block of size N and cap d, an extension i→j has weight binom(N−i,j−i) for j<d and 1 for j=d. Multiply the three weights and sum chains of each rank set to obtain f, then apply the flag transform. A flag chooses at most d−1 individual elements before taking a whole block, so Γ has parameter degrees at most (1,2,3). Interpolate Γ on a 2×3×4 grid.",
    "progress_signal": "Fix a,b and isolate all negative intervals of disc(Γ) in c, including the unbounded tail. An admissible integer c and its exact negative discriminant settle that instance."
  },
  {
    "idea": "Test rank-seven transversal matroids on four blocks of sizes a,b,c,d≥4 with slot sets {1,2,3}, {3,4,5}, {5,6,7}, {2,4,7}.",
    "why": "Unlike the disjoint capped blocks, overlapping slot sets produce intersecting rank-five flats. This adds structural variation without making the four-parameter interpolation large.",
    "compute": "For block counts u, compute R(u)=min_I(|⋃_{i∈I}N_i|+Σ_{i∉I}u_i), where N_i are the slot sets. Retain flat types for which every available one-element extension raises rank; only counts 0,1,2 or the whole block need testing. Weight a type extension u→v by ∏_i binom(n_i−u_i,v_i−u_i). Apply the flag transform. At most two individual elements per block are selected along a flag, so the grid {4,5,6}⁴ recovers Γ exactly.",
    "progress_signal": "Isolate the cubic discriminant in one block size after fixing the other three. A negative integer evaluation gives a witness without enumerating labeled flats."
  },
  {
    "idea": "Truncate affine geometry with subfield-rational directions at infinity to rank six: q=s^k, k≥2, affine dimension n≥5.",
    "why": "Affine lines have either q or q+1 selected points, yet all extension counts fit in 12 types. The cost is low at fixed s,k; varying the extension degree k is the more expensive part.",
    "compute": "Retain columns (1,v) for v∈F_qⁿ and (0,w) for the F_s-projective directions. Use infinity types I_i of rank i≤5, affine types A_j of rank j+1≤5, and the top. The extension counts I_i→I_j, A_i→A_j, I_i→A_j are respectively [n−i:j−i]_s, [n−i:j−i]_q, q^{n−j}[n−i:j−i]_q. Use W⁻¹Y modulo x³ to obtain the rank-six gamma discriminant.",
    "progress_signal": "At fixed s,k the discriminant is polynomial in u=sⁿ. Exact sign isolation followed by a power check decides every n≥5 for that pair."
  },
  {
    "idea": "Use the cyclic gain expansion of K_{2,5}: take the seven coordinate vectors and all e_i−ζ^a e_j over oriented graph edges, with ζ a primitive mth root and 0≤a<m.",
    "why": "The gain order changes the weights of block mergers but not absorption into the zero set. The shape computation costs more than the Gaussian recurrences, but a single parameter polynomial decides all m≥2.",
    "compute": "A shape consists of a labeled zero set and a partition of the remaining vertices into connected blocks. To pass to a specified coarser shape, absorb its designated blocks into the zero set; merging the remaining u blocks into v has multiplicity m^{u−v}. Sum products along chains of each interior rank set, using rank 7 minus the number of nonzero blocks. Apply the flag transform. Every full path absorbs at least one block, so Γ has degree at most six in m.",
    "progress_signal": "Seven integer evaluations suffice to interpolate Γ before taking its cubic discriminant. Isolate negative intervals and test for integers m≥2; no numerical arithmetic with ζ is required."
  },
  {
    "idea": "Truncate two independently truncated branches of lines: T₇(B(4,m,p)⊕B(5,n,q)), where B(d,h,s)=T_d(U_{2,s}^{⊕h}) and all parameters are at least three.",
    "why": "The two branch tops cannot lie on the same proper flag. This tests a stronger interaction than three uniform blocks, at the cost of a larger four-parameter sign problem.",
    "compute": "Split each flag rank into weakly increasing branch ranks. In each branch discard the suffix at its top rank d. For the remaining ranks w_i, take the coefficient of ∏y_i^{w_i−w_{i−1}} (w₀=0) in (1+Σ_i(sy_i+y_i²)+sΣ_{i<j}y_i y_j)^h. Multiply branch counts, sum over splits, and apply the flag transform. Only terms using at most d−1 nonconstant factors contribute.",
    "progress_signal": "Begin on integer rays with unequal branch growth. Exact isolation of the cubic discriminant along a ray gives all its negative intervals; report an integer parameter quadruple and negative discriminant, not merely a negative value at nonintegral parameters."
  },
  {
    "idea": "Search cycle matroids of K_{a,b}, 2≤a≤b, comparing balanced and unbalanced graphs beyond the known positive checks.",
    "why": "Contractions compress to polynomially many states, but rank and root-test cost grow with a+b. The exact gamma discriminants 33861 for K_{2,4} and 105749 for K_{3,3} support the conjecture in those cases; neither is a witness.",
    "compute": "State (i,j,k) has two independent color classes and k universal vertices. Count connected partitions leaving p red and q blue singletons and h other blocks; each other block must contain a universal vertex or meet both colors. The transition count is i!j!k! times [u^i v^j w^k] of u^p v^q(exp(u+v+w)−exp(u)−exp(v)+1)^h/(p!q!h!). Truncate the series at the indicated degrees. Use these counts in the W⁻¹Y top-column recurrence, with rank gap i+j+k−p−q−h.",
    "progress_signal": "For each new pair, give P=H* and the Sturm variations of P/gcd(P,P′) at −∞ and 0. A deficit against its degree certifies failure; equality excludes only that pair."
  }
]
