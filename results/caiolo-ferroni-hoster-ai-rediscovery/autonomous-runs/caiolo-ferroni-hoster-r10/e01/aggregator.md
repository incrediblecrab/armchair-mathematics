[
  {
    "idea": "Rank-7 hyperplane pencils with the common flat deleted. The parallel affine layers are the same search: take k directions in F_p² under a projection F_p⁷ → F_p², retaining points with image in those directions but not zero, for 2 ≤ k ≤ p+1.",
    "why": "Best cost-to-coverage ratio: eight rank states suffice, and one quartic sign test covers every admissible k at a fixed prime p. The affine-layer formulation omits only the endpoint k=p+1.",
    "compute": "Write [a:b]_p for a Gaussian binomial. The upper-flat count matrix has Z_0j=k p^(6-j)[5:j-1]_p+p^(2(7-j))[5:j-2]_p for 1≤j≤6, Z_00=Z_07=1, and Z_ij=[7-i:j-i]_p for 1≤i≤j≤7. Use this incidence solve throughout the list: for rank gap d, set B_uv=(-x)^d Z_uv and S_uv=(-1)^d(1+x+⋯+x^d)Z_uv. Then H*=(S⁻¹B)_{bottom,top} by the reduced-kernel inverse. The same solve works when Z_uv counts u-flats below a fixed v-flat. At rank r, put l=floor((r-1)/2) and extract R from H*=x^l(1+x)^(r-1-2l)R((1+x)²/x).",
    "progress_signal": "Only the first row depends on k, so R is affine in k and disc(R) has degree at most four in k. Isolate its negative intervals and test for integers in [2,p+1]. Here and below, at ranks 6–8, an explicit matroid parameter, its exact R, and disc(R)<0 certify failure. Conversely, disc(R)≥0 excludes that parameter: R is quadratic or cubic with nonnegative coefficients by Theorem 4.9, and every nonpositive root lifts to negative real x."
  },
  {
    "idea": "Truncate PG(g−1,q) plus n coloops to rank r, testing (g,r)=(6,6) with n≥0 and (4,7) with n≥4.",
    "why": "Two proposals share one small calculation and supply specific parameter scales. At rank six the normalized unperturbed polynomial tends to (1+x)^5; at rank seven the leading constant-term contributions from flat types (2,4) and (3,3) exchange dominance near n=4q.",
    "compute": "A proper flat has type (a,b), a projective vector dimension and a coloop count, with a+b<r. The number of (i,j) below it is [a:i]_q binom(b,j); below the top it is [g:i]_q binom(n,j). Apply the incidence solve. Only the counts below the top depend on n, so each coefficient of R has degree at most r−1 in n.",
    "progress_signal": "For each prime power q, recover R exactly from at most r evaluations and isolate the negative intervals of disc(R) in n. This tests all admissible n, not just the predicted scales n≈4q or n≈q^j."
  },
  {
    "idea": "Complete graphic matroids M(K_n), starting at n=9.",
    "why": "This is the cheapest search of unbounded degree. K₈ is already an exact positive control: its gamma polynomial 5040+147518t+416724t²+85680t³ has signs −,+,−,+ at −∞, −1, −1/4, 0, so all three roots are negative.",
    "compute": "Let c(m,k) be an unsigned Stirling number of the first kind and J_d=x+⋯+x^(d−1), with J_1=0. Compute A_1=1, A_m=Σ_{k<m}c(m,k)J_{m−k}A_k, and H_n=Σ_{k≤n}c(n,k)A_k. This groups the paper's Möbius-weighted chains by block count in the partition lattice. Extract G_n from H_n=(1+x)^(n−2)G_n(x/(1+x)²).",
    "progress_signal": "For Q=G_n/gcd(G_n,G_n′), compare its degree with the Sturm variation difference V(−∞)−V(0). A strict deficit, reported with n, G_n, and the two exact sign lists, certifies failure; equality excludes that n even if G_n has repeated roots."
  },
  {
    "idea": "Affine lifts of two skew lines, including the two projective 4-spaces with their common plane deleted.",
    "why": "At rank six, two independently variable line sizes give a quadratic root test. The deleted-plane proposal is the full-direction specialization of the same construction at rank seven, so it needs no separate lattice algorithm.",
    "compute": "Project F_q^(k+4) onto two complementary coordinate planes with kernel dimension k. Retain all projective lifts of m selected directions in one plane and n in the other. Start with k=2, q prime, 2≤m,n≤q; use k=3 and m=n=q+1 for the deleted-plane family over any prime power. A nonbottom type (h,a,b) records kernel intersection dimension and the two projected dimensions. Its number of subflats of type (j,c,e) is [h:j]_q q^((h−j)(c+e))L_m(a,c)L_n(b,e), where L_m(2,1)=m and other feasible local counts are one. Exclude positive-dimensional kernel-only types.",
    "progress_signal": "At k=2, R is affine separately in m and n, so its discriminant is at most quadratic in n. For fixed q,m test the endpoints and, for a convex quadratic, the integers nearest its in-range vertex. For the full-direction k=3 specialization, isolate the discriminant's negative intervals in q and check for prime powers."
  },
  {
    "idea": "Rank-7 pencils of legs, with or without their tip. Merge the graphic thagomizer, its equal-leg generalization, and the tip-deleted version with three long legs.",
    "why": "The graphic case is exactly the retained-tip case with two points per leg. Varying leg sizes or deleting the tip changes the flag weights while preserving a two-kind flat description; no Kazhdan–Lusztig computation is needed.",
    "compute": "Use vectors e_i+t e₀ for t=0,…,m_i−1. Test n≥7 equal legs of size m≥2 with e₀ retained, or three size-m legs and n≥3 size-two legs with e₀ deleted and m≥3. A proper flat is a transversal A of rank j or a saturated union B of j legs of rank j+1. Include the empty-leg B only when the tip is retained. For an upward step, choose newly occupied legs by binomial coefficients within each size class; multiply by their sizes only if the destination is A. Forbid B→A. Add one rank-7 top and apply the incidence solve.",
    "progress_signal": "At fixed leg sizes, each coefficient of R has degree at most six in the variable leg count, since a proper flag occupies at most six legs. Seven evaluations followed by exact sign isolation test the whole integer tail. Run the m=2 graphic slice once, not as a separate family."
  },
  {
    "idea": "Rank-7 affine geometry with a projective plane retained at infinity.",
    "why": "A single parameter changes the relative Möbius weights of lines according to their direction. Just 20 flat types cover every prime power q, making a whole-family test cheaper than a multiparameter grid.",
    "compute": "Take columns (1,v) for v∈F_q⁶ and the projective points (0,d) of a fixed 3-space D. Use infinity types I_i and affine types A_(b,h), where b is the direction dimension and h its intersection dimension with D. The downward counts are Z(I_i,I_j)=[j:i]_q, Z(I_i,A_(b,h))=[h:i]_q, and Z(A_(a,i),A_(b,h))=q^(b−a+(h−i)(a−i))[h:i]_q[b−h:a−i]_q for feasible indices. Their ranks are i and b+1.",
    "progress_signal": "Compute the cubic R over Z[q] and isolate the real zeros of disc(R). A negative interval containing a prime power gives a witness; if none does, the entire family is excluded."
  },
  {
    "idea": "Rank-8 free expansions of the doubled Vámos block ranks.",
    "why": "This tests an incidence pattern unlike the projective and graphic families: five block pairs have rank six, while the sixth spans. It costs more per evaluation but still has at most 625 candidate flat types, independent of block sizes.",
    "compute": "Use block sizes s=(m,m,n,n), m,n≥4. Set c(∅)=0, singleton values to 4, c(CD)=8, other pair values to 6, and larger-set values to 8. The matroid rank is r(a)=min_S(c(S)+Σ_{i∉S}a_i). Enumerate a_i∈{0,1,2,3,s_i}; retain a exactly when adding one element in any nonfull coordinate raises rank. For retained b≤a, the downward count is ∏_i binom(a_i,b_i). Apply the incidence solve with these ranks.",
    "progress_signal": "Compute the cubic R for fixed m symbolically in n. Full blocks can be capped at four for rank tests, and every nonconstant binomial multiplicity has lower index at most three. Exact sign isolation therefore tests all n≥4 on each slice."
  },
  {
    "idea": "Rank-7 truncations of four uniform lines of sizes a₁,…,a₄≥3 and one uniform plane of size b≥4.",
    "why": "Five independently tunable block sizes normally make a search expensive. Here only 15 evaluations recover the full polynomial, including asymmetric line sizes that a diagonal search alone would miss.",
    "compute": "Use block-rank vectors of total rank below seven and one top. In U_{s,n} the upward count from i to j is binom(n−i,j−i) for i≤j<s and one for j=s. Multiply across blocks. Each flag chooses at most one individual point per line and at most two in the plane, so R is symmetric multiaffine in the a_i and at most quadratic in b. Interpolate on a₁=⋯=a₄=a at a=3,…,7 and b=4,5,6; replace a^j by e_j(a₁,…,a₄)/binom(4,j).",
    "progress_signal": "Use the reconstructed R to test unequal line sizes exactly. With four sizes fixed, isolate the discriminant's negative intervals in the fifth rather than imposing a size cutoff."
  },
  {
    "idea": "Projective geometries glued along a retained flat, with the mixed-field point gluing and its point-deleted 2-sum as variants.",
    "why": "The rank-6 shared-line and rank-7 shared-flat truncations use the same subflat counts. When the overlap is a point, the two field sizes can vary independently; deleting that point changes just one lattice element.",
    "compute": "For two projective blocks with common vector space D, label a flat (s,i,j) by its common-intersection dimension and its two dimensions modulo that intersection. Inside (S,I,J) its multiplicity is [S:s]_q[I:i]_q[J:j]_q q^((S−s)(i+j)); rank is s+i+j. For truncation to rank six or seven, keep lower ranks and count subflats of the new top using the ambient dimensions. For a common point over local fields q,u, replace [J:j]_q by [J:j]_u and the lift factor by q^((S−s)i)u^((S−s)j). Test retained PG(2,q) and PG(4,u) with q,u powers of two, and point-deleted PG(3,q) and PG(3,u) for prime powers q,u; for deletion omit only (1,0,0).",
    "progress_signal": "Start with the rank-6 shared-line quadratic. For fixed dimensions isolate disc(R) in q; for a mixed-field pair fix one field and isolate in the other, checking only admissible field sizes. A negative real interval without an admissible parameter is not a witness."
  },
  {
    "idea": "Rank-7 truncations of two rank-4 branches, each itself a truncation of a direct sum of uniform lines.",
    "why": "The intermediate truncations distinguish flags that fill a branch from flags that use both branches partially. This is not the single truncation of five uniform blocks above, but it costs a four-parameter search.",
    "compute": "In B(m,q)=T₄(U_{2,q}^{⊕m}), a proper type (i,j) has i whole lines and j single points on other lines, with 2i+j<4. Its number of (a,b)-subflats is binom(i,a)Σ_c binom(i−a,c)q^c binom(j,b−c). Below a whole branch the count is binom(m,a)binom(m−a,b)q^b. Multiply branch counts for T₇(B(m,q)⊕B(n,p)), retaining total ranks below seven and one top. All four parameters are integers at least three; q,p here are line sizes, not field orders.",
    "progress_signal": "Compute the cubic R on asymmetric slices first. Fix three parameters and isolate disc(R) in the fourth to distinguish an actual failing integer from a near collision."
  },
  {
    "idea": "Rank-8 union of the two axes and the diagonal in W⊕W, W=F_q⁴.",
    "why": "Contracting one projective copy identifies the other two. This gives a distinct one-parameter test, ranked last because counting triples of subspaces is more expensive than the two-block calculations.",
    "compute": "A flat is a triple of subspaces of W with all pairwise intersections equal to T. Its type (t;u₁,u₂,u₃) records dim T and dimensions modulo T; rank is 2t+Σu_i. To count subflats (s;v₁,v₂,v₃), choose an s-space in T, then pairwise disjoint traces K_i in its (t−s)-dimensional quotient. For k_i=dim K_i multiply the trace count by ∏_i [u_i:v_i−k_i]_q q^((t−s−k_i)(v_i−k_i)). The trace count is exact by finite subspace enumeration; symbolically, the intersection of K₃ with K₁⊕K₂ is the graph of an isomorphism between equal-dimensional subspaces. Use the resulting downward counts in the incidence solve.",
    "progress_signal": "Test small prime powers with the cubic discriminant before constructing its symbolic polynomial in q. A negative specialization certifies failure; nonnegative samples alone do not exclude the family."
  }
]
