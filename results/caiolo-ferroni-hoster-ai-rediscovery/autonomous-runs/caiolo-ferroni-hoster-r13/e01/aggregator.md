[
  {
    "idea": "Test punctured hyperplane pencils first. The rank-seven parallel affine slices are the same construction in homogeneous coordinates.",
    "why": "This has the cheapest whole-parameter test: at fixed field size the rank-six discriminant is at most quadratic in the number of retained directions. The rank-seven version costs only a quartic.",
    "compute": "In F_q^r take W of codimension two and retain the projective points outside W over m selected quotient directions. A nonbottom flat has type (a,b)=(intersection dimension with W, image dimension), with b=1 or 2. Below (a,b), the count of compatible type (c,e) is [a choose c]_q q^((a−c)e), multiplied by m exactly when e=1 and b=2. Count flags by multiplying these counts. Here and below, for proper-rank set R={1,…,r−1}, let f(T) count flags of ranks T, f(∅)=1, and β(U)=Σ_{T⊆U}(−1)^(|U|−|T|)f(T). Theorem 4.9 gives G(z)=Σ_S β(R∖S)z^|S| over nonconsecutive S⊆{1,…,r−2}, with H*=(1+x)^(r−1)G(x/(1+x)²).",
    "progress_signal": "Each flag introduces m at most once. At rank six test m=2, q+1 and the integers flanking any interior discriminant minimum; at rank seven isolate the discriminant roots in m and test the admissible slice counts. A negative discriminant of the actual quadratic or cubic G is an exact witness: G has nonnegative coefficients and positive constant term, and each negative real G-root lifts to two negative real H*-roots."
  },
  {
    "idea": "Extend the complete-graph calculation from K₉ upward.",
    "why": "This is the cheapest increasing-rank search and has an exact checkpoint. For K₈, G(t)=5040+147518t+416724t²+85680t³ has signs −,+,−,+ at −∞, −1, −1/4, 0. Its three negative roots account for all six roots of H*, so K₈ is not a candidate.",
    "compute": "Let c(b,k) be an unsigned first-kind Stirling number and J_d=x+⋯+x^(d−1), with J₁=0. Set R₁=1, R_b=Σ_{k<b}c(b,k)J_{b−k}R_k and H_n=Σ_b c(n,b)R_b. These are the absolute interval Möbius sums over partition coarsenings; the initial factor has no J. Sliding coefficient sums give all H_n through N in O(N³) integer operations.",
    "progress_signal": "Extract G using r=n−1. For Q=G/gcd(G,G′), report n, G, and the Sturm count on (−∞,0). A count below deg Q certifies failure; equality excludes that n, not the family."
  },
  {
    "idea": "Search the four-block Vámos-type expansions together, starting with asymmetric block sizes.",
    "why": "Five block pairs have exceptional rank while the sixth spans. This gives independent control over inequivalent flags. The paired-size rank-eight proposals are slices of the four-size family, not separate searches.",
    "compute": "Use profiles (singleton rank d, exceptional pair rank h, total rank r) equal to (3,5,6), (4,5,6), or (4,6,8). Set c(∅)=0, c({i})=d, c(pair)=h except c({3,4})=r, and c=r on larger sets. For block counts v use rank min_J(c(J)+Σ_{i∉J}v_i). Enumerate v_i∈{0,…,d−1,n_i}; retain v exactly when every available single-element addition raises rank. A fixed v-flat has ∏_i binom(n_i−v_i,w_i−v_i) supersets of compatible type w. Use these counts for f and G.",
    "progress_signal": "Interpolate G, not its higher-degree discriminant: each coefficient has degree at most d−1 per block size, since a flag selects at most d−1 individual elements before taking the whole block. Start with the 3⁴ grid for (3,5,6); then test unequal-size slices of the rank-eight cubic. Report explicit sizes, G, and a negative discriminant."
  },
  {
    "idea": "Compare parallel connections of PG(3,q) and PG(3,s) with their common-point deletions.",
    "why": "One 32-state model tests two distinct matroids. Deleting the joining point p removes exactly its singleton flat: every larger flat through p contains a projective line through p and is still spanned after deletion.",
    "compute": "Use type (i,j,c), where c indicates containment of p and the component ranks are i+c and j+c. The rank is i+j+c. Below (i,j,c) the count of compatible type (u,v,e) is [i choose u]_q [j choose v]_s q^((c−e)u)s^((c−e)v). Compute flags from bottom to (3,3,1), then repeat with state (0,0,1) omitted before counting flags. This also covers the proposed represented 2-sums s=q^k.",
    "progress_signal": "At fixed q isolate the negative intervals of each cubic discriminant as a polynomial in s. Test prime powers for the parallel connection and powers q^k, k≥2, for the represented deletion. Record which matroid produced the witness; their polynomials need not agree."
  },
  {
    "idea": "Test rank-seven affine geometry over F_(q²) with only F_q-rational directions at infinity.",
    "why": "There is just one parameter and two flat types per rank. Unlike a finite numerical sweep, one symbolic discriminant can decide the whole family.",
    "compute": "Put Q=q². For ranks i<j and types I (at infinity), A (affine), use upper-flat counts II=[6−i choose j−i]_q, IA=[7−i choose j−i]_Q−[6−i choose j−i]_Q, AI=0, AA=[7−i choose j−i]_Q. The I,A entry of the matrix product through ranks 0,T,7 is f(T). Form the cubic G and its discriminant in Z[q].",
    "progress_signal": "Isolate the negative discriminant intervals exactly and check them for prime powers, including the unbounded interval. The limiting collision of roots at −1 is motivation only; a specialized negative integer discriminant is the certificate."
  },
  {
    "idea": "Test both rank-six and rank-seven truncations of projective geometry with a subspace deleted.",
    "why": "Both ranks use one closed flag formula, with no flat enumeration. Fixed codimension reduces an unbounded search over ambient dimension to a univariate sign problem.",
    "compute": "In F_q^n delete the points of a k-dimensional W and truncate to r=6 or 7. For nonempty T={t₁<⋯<t_j}⊆{1,…,r−1}, use f(T)=([n choose t₁]_q−[k choose t₁]_q)∏_{i=2}^j[n−t_{i−1} choose t_i−t_{i−1}]_q. Only the smallest subspace must be checked for survival. Compute the quadratic or cubic G. At fixed q and c=n−k, express its discriminant in N=q^n by substituting q^k=N/q^c.",
    "progress_signal": "An admissible power q^n in a negative interval gives explicit (r,q,n,k). If no such power occurs, that entire fixed-(r,q,c) slice is excluded."
  },
  {
    "idea": "Add free points before truncating either one projective geometry or two projective solids meeting in a line.",
    "why": "A single Boolean coordinate handles both perturbations. The one-geometry rank-seven case needs at most 29 types; the intersecting-solids rank-six case adds inequivalent old flats while retaining a quadratic root test.",
    "compute": "Adjoin n coloops to the old matroid and truncate at its old rank r. For PG(6,q), the old subflat count from dimension i down to u is [i choose u]_q. For the two solids use type (k,a,b): common-intersection dimension k and projected dimensions a,b in the two solids. Its count of subflats (l,c,d) is [k choose l]_q[a choose c]_q[b choose d]_q q^((k−l)(c+d)). Attach a new-point count j to each type and multiply downward transitions j→h by binom(j,h). Start at the untruncated top and visit only proper ranks below r.",
    "progress_signal": "At fixed q, each gamma coefficient has degree at most r−1 in n because no proper flat uses more than r−1 new points. Isolate negative discriminant intervals and test integer n≥0. For the single geometry, n near q^k, 1≤k≤6, gives inexpensive first specializations before isolation."
  },
  {
    "idea": "Test the intermediate monomial arrangement A₇³(m) for all integers m≥2.",
    "why": "Marked and unmarked coordinates give different interval weights at the same rank. Seven exact polynomial evaluations suffice for the entire parameter family, although each costs more than a two-type flag calculation.",
    "compute": "Use normals e₁,…,e_k and e_i−ζ^a e_j for ζ of order m. In the recursion for A_n^k, enumerate a zero set Z of size z containing h marks and a partition π of the rest into b blocks. Exclude an unmarked singleton Z and skip rank jump d=n−b=0. Multiplicity is m^(n−z−b). The lower characteristic polynomial is ∏_{B∈π}∏_{j=1}^{|B|−1}(t−j), times (t−(z−1)(m−1)−h)∏_{i=0}^{z−2}(t−1−im) if z>0. With R=χ/(t−1), multiply by (−x)^(d−1)R(1/x) and the upper H* for A_b^l. Here l=b if z>0; otherwise l counts marked or nonsingleton blocks. Sum with multiplicities, starting at H*₀=1.",
    "progress_signal": "The recursion bounds each coefficient of H*₇,₃ by degree six in m. Interpolate at m=2,…,8, extract G, and isolate the roots of its degree-at-most-24 discriminant. Testing the negative intervals for integers decides the family without a cutoff."
  },
  {
    "idea": "Search rank-seven truncated sums with independently weighted rank-three petals.",
    "why": "One exceptional petal changes the incidence weights without changing the rank. Even with arbitrarily many repeated petals only six nonconstant factors need be expanded.",
    "compute": "Take Tr₇(C_a ⊕ C_b^⊕m), where C_s=Tr₃(U₂,ₛ ⊕ U₂,ₛ), a,b≥3, m≥2. For selected ranks T={t₁<⋯<t_k}, form the one-petal polynomial P_s over weak rank sequences 0≤u₁≤⋯≤u_k≤3, with monomial ∏z_i^u_i. Its weight is 1, 2s, s²+2, or 2s²+2s according as the sequence visits neither of ranks 1,2, only 1, only 2, or both. Extract f(T) at exponents T from P_a P_b^m; truncate the binomial expansion in P_b−1 after its sixth power.",
    "progress_signal": "For fixed a,b, the cubic discriminant has degree at most 24 in m. Isolate its negative intervals and test integer multiplicities; a nested-set obstruction without a negative discriminant is not a witness."
  },
  {
    "idea": "Search rank-seven laminar matroids with two differently capped branches.",
    "why": "Independent rank-four and rank-five branch tops give more freedom than identical petals, at the cost of four parameters rather than three.",
    "compute": "Take Tr₇(Tr₄(U₂,ₘ^⊕a) ⊕ Tr₅(U₂,ₙ^⊕b)), a,b≥4 and m,n≥3. A proper branch type (i,j) has i isolated points and j whole lines. For line size s, the subflat count of type (u,v) is binom(j,v)Σ_w binom(j−v,w)binom(i,u−w)s^w. For counting below a branch top use (0,number of lines), but assign the top its capped rank. Multiply branch counts for proper pairs of rank sum below seven; count below the root using the pair of branch tops. Compute f and the cubic G.",
    "progress_signal": "Start with asymmetric tuples, then hold three parameters fixed and isolate the discriminant in the fourth. A negative value with its tuple and cubic certifies failure; the incompatibility of the branch tops alone does not."
  },
  {
    "idea": "Search rank-six truncations of the graphic matroids of K_{a,b}.",
    "why": "The two part sizes change the relative abundance of star and cycle flats. Each proper-flat representative uses at most ten vertices, independent of a,b.",
    "compute": "For a,b≥2 and a+b≥8, group proper flats by counts n_ij of nontrivial components K_{i,j}. Their rank is k=Σ(i+j−1)n_ij≤5. With A=Σi n_ij and B=Σj n_ij, multiplicity is (a)_A(b)_B / ∏((i!j!)^n_ij n_ij!), using falling factorials. For each nonempty rank set T ending at k, count flags of the earlier ranks inside one representative per profile and sum with these multiplicities. Apply the flag transform to get the quadratic G.",
    "progress_signal": "The discriminant has degree at most ten in each part size since A,B≤5. At fixed a, isolate negative intervals in b and check admissible integers. Nonreal roots of an interval characteristic polynomial do not certify failure of H*."
  },
  {
    "idea": "Test the rank-nine direct sums PG(6,q) ⊕ U₂,ₘ with a quartic real-root test.",
    "why": "This reaches higher rank while keeping every flag count affine in m. It ranks lower because the fixed-m large-q evidence favors real-rootedness and a quartic discriminant sign alone cannot decide the search.",
    "compute": "For flags through ranks 0,T,9 sum over weakly increasing coordinate ranks (a_i,b_i) from (0,0) to (7,2) with the specified rank sums. Weight each path by the Gaussian multinomial of the increments in a and multiply by m exactly when some b_i=1. From G form the 4-by-4 coefficient matrix of (G(u)G′(v)−G(v)G′(u))/(u−v). Real-rootedness of the quartic is equivalent to positive semidefiniteness of this Bézout matrix.",
    "progress_signal": "A negative principal minor at an explicit prime power q and integer m≥3 is an exact certificate. At fixed q each minor has degree at most eight in m; isolate their roots and check signs both between roots and at admissible integer endpoints."
  }
]
