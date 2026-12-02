[
  {
    "idea": "Test PG(6,q) ⊕ U_{2,n}, varying the prime power q and the line size n ≥ 3 independently; n=q+1 is already included.",
    "why": "This has the clearest target for a counterexample at low cost: a 24-state recurrence gives a limiting quartic with a double zero. Independent parameters can split that zero in ways the diagonal n=q+1 cannot detect.",
    "compute": "Put t=1/q, u=1/(n−1), and B_d=x+⋯+x^(d−1), with B_1=0. For 0≤a≤7, 0≤b≤2 compute h[a,b]=1+Σ [a choose i]_t e[b,j] B_d h[i,j] over i≤a, j≤b, d=a+b−i−j>0. The brackets are Gaussian binomials; e[2,1]=1+u and all other e[b,j]=1. Theorem 4.1 gives H*=q^21(n−1)h[7,2]. Write h[7,2]=x⁴Q((1+x)²/x). At t=u=0, Q(y)=y²(y²+13y+15).",
    "progress_signal": "Compute the principal minors of the 4-by-4 Hermite matrix of Q from its Newton sums. A negative minor at explicit (q,n), reported with Q and the minor value, certifies nonreal roots. At fixed q, isolate the minor zeros in u to cover all n. The limiting double zero is not itself a witness."
  },
  {
    "idea": "Test the point 2-sums PG(d−1,q) ⊕₂ PG(3,s), first d=3 and then d=4.",
    "why": "Deleting the shared point from the parallel connection P subtracts (1+x)H*_{P/p} from H*_P. This gives a concrete mechanism for losing real-rootedness, with independently variable densities and only 23 or 31 flat types.",
    "compute": "A type (a,b,e) records component dimensions and the shared-point indicator; rank is a+b−e. Delete only (1,1,1). Form Z_vu counting type-u subflats of one type-v flat, including equality. Multiply the two component counts: in a c-space avoiding the point there are [c choose a]_q avoiding subspaces and none containing it; in a c-space containing it the counts are q^a[c−1 choose a]_q and [c−1 choose a−1]_q. Use s in the second component. The reusable subflat recurrence from Theorem 4.1 is W_vu=(−1)^j(Z⁻¹)_vu, H_v=W_v0+Σ W_vu B_j H_u over lower ranks, j=r_v−r_u, with 0 the bottom type. Extract G from H_top=(1+x)^(r−1)G(x/(1+x)²).",
    "progress_signal": "Report (d,q,s), G, and a negative discriminant: G is quadratic at rank six and cubic at rank seven. By gamma positivity, its real roots are negative, so this tests H* itself. At fixed q the discriminant is a polynomial in s, allowing exact sign isolation before selecting a prime power."
  },
  {
    "idea": "Search projective hyperplane pencils with the common flat either retained or removed, starting at rank six.",
    "why": "One computation covers the retained-hyperplane and deleted-hyperplane proposals without identifying their different matroids. Every flag depends affinely on the number k of retained directions, so an entire pencil-size sweep costs only a quadratic minimization.",
    "compute": "Project F_q^r onto F_q² for prime q. Keep points projecting onto the first k directions in slope order 0,…,q−1,∞, with k≥2; separately choose whether to keep the projective kernel. A spanned subspace has type (d,j)=(dimension, projection dimension). For j=1 its direction must be retained; if the kernel was removed, exclude (d,0) for d>0. From (d,j) to subflat (e,l) the count is [d−j choose e−l]_q [j choose l]_q q^(l(d−j−e+l)) for feasible dimensions, replacing [2 choose 1]_q by k. Apply the subflat recurrence. A descending flag makes the transition 2→1 at most once.",
    "progress_signal": "At r=6, write G=a+bz+cz². For each q and kernel choice, minimize b²−4ac over admissible integer k by testing the endpoints and integers bracketing an interior convex vertex. A negative value certifies the specified pencil; a nonnegative minimum clears every k for that choice. At higher rank use a square-free Sturm count."
  },
  {
    "idea": "Test rank-six free extensions Tr₆(PG(5,q) ⊕ U_{n,n}).",
    "why": "The unextended geometry has five roots tending to −1 as q grows. Adding free points perturbs this collision while keeping the computation to at most 22 types, and all extension sizes can be tested at once for each q.",
    "compute": "Proper types (i,j) consist of an i-subspace and j new elements, i+j≤5. Inside (k,l) their multiplicity is [k choose i]_q binom(l,j); for counts below the rank-six top use (k,l)=(6,n). Apply the subflat recurrence through x². If h_i=[x^i]H*, the gamma coefficients are a=h₀, b=h₁−5h₀ and c=h₂−3h₁+5h₀.",
    "progress_signal": "For n≥5 the type list is fixed and only top counts depend on n, with degree at most five. Recover D=b²−4ac exactly as a polynomial of degree at most ten in n. Isolate its negative intervals and check them for integers; test n<5 separately. A witness requires q,n and the exact negative D."
  },
  {
    "idea": "Test Tr₇(PG(3,p) ⊕ PG(3,q)) for independent prime powers p,q.",
    "why": "There are only 22 proper flat types. Above a (2,2)-flat the reduced characteristic polynomial has discriminant (p−q)²−2(p+q)+1, so balanced and unbalanced fields probe genuinely different interval behavior.",
    "compute": "Keep dimension pairs (a,b) with 0≤a,b≤4 and a+b≤6, plus one rank-seven top. Below (c,d), type (a,b) has multiplicity [c choose a]_p [d choose b]_q; use (4,4) for counts below the top but rank seven for its rank gaps. The subflat recurrence gives H* and its gamma cubic G over Z[p,q].",
    "progress_signal": "At fixed p, isolate the negative intervals of disc(G) in q and check for admissible prime powers. Report the two field sizes, G, and its negative discriminant. The sign change of the interval discriminant alone does not count."
  },
  {
    "idea": "Search the rank-seven four-block Vámos-type expansion, first on the paired-size slice (m,m,n,n), then with four independent sizes.",
    "why": "Five block pairs are rank-five flats but the exceptional pair C,D is a rank-six flat. Changing block sizes reweights flags across different rank gaps. The four-parameter search needs only 81 interpolation samples, not enumeration at large sizes.",
    "compute": "For block sizes n_i≥3 set f(∅)=0, f(singleton)=3, f(CD)=6, f(other pair)=5, and f(J)=7 for |J|≥3. Use the integral polymatroid expansion with rank R(c)=min_J(f(J)+Σ_{i∉J}c_i). Among at most 256 profiles c_i∈{0,1,2,n_i}, retain those for which adding any missing element raises rank. The downward multiplicity from v to u≤v is ∏ binom(v_i,u_i). Apply the subflat recurrence to obtain the gamma cubic.",
    "progress_signal": "Each flag chooses at most two individual elements per block before taking it whole, so each gamma coefficient has degree at most two in each n_i. Interpolate on {3,4,5}⁴, then isolate the cubic discriminant on integer parameter rays. A negative evaluation at four stated sizes is a certificate."
  },
  {
    "idea": "Sweep complete-graph cycle matroids M(K_n), starting at n=9 rather than repeating n=8.",
    "why": "This is the cheapest increasing-rank search: partition-lattice Möbius weights aggregate by block count into unsigned Stirling numbers of the first kind c(a,b). The supplied n=8 calculation already supports the conjecture.",
    "compute": "Set T₁=1, T_a=Σ_{b=1}^{a−2} c(a,b) B_(a−b) T_b, and H_n=Σ_{a=1}^n c(n,a)T_a. Extract G_n using exponent n−2 in the gamma expansion. Sliding sums for the B factors compute all polynomials through n in O(n³) integer operations.",
    "progress_signal": "The exact baseline G₈=5040+147518z+416724z²+85680z³ has signs −,+,−,+ at −5,−1,−1/4,0, accounting for all three roots. For n≥9, report n, G_n, and Sturm endpoint variations if the negative-root count of G_n/gcd(G_n,G_n′) falls below its degree."
  },
  {
    "idea": "Sweep projective geometries PG(r−1,q), increasing rank first at q=2.",
    "why": "Only one state per rank is needed. Small fields deserve priority: at fixed r the rescaled gamma polynomial tends to Σ_k binom(r−1−k,k)z^k, which has simple negative zeros, so sufficiently large fields at that rank cannot fail.",
    "compute": "Directly from signed reversal of the characteristic kernel on a j-space, the off-diagonal weight is C_j(x)=∏_{i=1}^{j−1}(q^i x−1). Compute H₀=1 and H_a=Σ_{j=1}^a [a choose j]_q C_j H_(a−j). This gives H_r over Z[q,x] without listing subspaces.",
    "progress_signal": "At a tested prime power, give (r,q), H_r and the Sturm variations at −∞ and 0 for its square-free part. A count deficit is decisive. To clear a fixed rank, isolate discriminant zeros in q, sample each complementary interval exactly, and check admissible boundary values separately."
  },
  {
    "idea": "Test rank-seven truncations of stars of lines with two spoke sizes.",
    "why": "Four integer parameters change the balance between Boolean flats avoiding the hub and connected flats containing it, yet only 49 proper types are needed.",
    "compute": "Over Q take hub e₀ and points e_i+t e₀ on p spokes with 1≤t≤a and q spokes with 1≤t≤b, where p,q≥1, p+q≥7 and 2≤a<b. Truncate to rank seven. Type (ε,u,v) records hub presence and active spokes of each size, of rank ε+u+v. Inside (δ,U,V), its multiplicity is binom(U,u)binom(V,v) for feasible containment, multiplied by a^u b^v exactly when δ=1 and ε=0. Use (1,p,q) for counts below the top and apply the subflat recurrence.",
    "progress_signal": "Compute the gamma cubic and isolate its discriminant along integer rays varying the spoke counts or sizes. Report p,q,a,b and a negative cubic discriminant; properties of the nested-set complex alone are not a certificate."
  },
  {
    "idea": "Test rank-seven truncations of m copies of PG(4,q) sharing a common PG(2,q), m≥3.",
    "why": "The field size controls intervals inside each branch, while m changes the prevalence of cross-branch flags. At fixed q even the unbounded branch count reduces to one degree-at-most-24 sign test.",
    "compute": "Use the points of the spaces C⊕B_i with dim C=3 and dim B_i=2 in their common direct-sum ambient space. A proper type (s,i,j) has common dimension s and respectively i,j branches of projection dimension one,two; its rank is s+i+2j≤6. Below (t,a,b) its count is [t choose s]_q q^((t−s)(i+2j)) times [Y^i Z^j](1+Y)^a(1+(q+1)Y+Z)^b for feasible types. Use (3,0,m) for counts below the rank-seven top and apply the subflat recurrence.",
    "progress_signal": "Only the top counts depend on m, with degree at most six. For each q, isolate the negative intervals of the gamma-cubic discriminant in m and check for integers m≥3. Report the geometry parameters, cubic, and exact discriminant."
  },
  {
    "idea": "Test the rank-eight doubled Vámos matroid union with two variable line sizes.",
    "why": "Unlike the four-block rank-seven construction, this preserves eight separate rank-two lines and changes their flag weights through matroid union. Its larger profile set makes it a costlier search, but only 25 size samples are needed.",
    "compute": "Let V be the rank-four Vámos matroid on pairs A,B,C,D with nonbases AB,AC,AD,BC,BD. Replace elements in A,B by m parallel copies and those in C,D by n copies, then take the union of two copies of that matroid on the same ground set. For t∈{0,1,2}⁸, encoding empty, singleton, whole line, use r(t)=min_S(2r_V(S)+Σ_{i∉S}t_i). Retain profiles where every available increment raises rank. Below t a feasible s has multiplicity ∏_{i:s_i=1,t_i=2}N_i, with N_i its line size. Apply the subflat recurrence.",
    "progress_signal": "Each singleton-to-whole transition occurs at most once per line in a flag. Interpolate the gamma cubic, of coefficient bidegree at most (4,4), on {3,…,7}². An integer pair m,n≥3 with negative cubic discriminant certifies failure."
  },
  {
    "idea": "Test rank-seven truncations of affine planes of two orders glued at one point.",
    "why": "This distinguishes point-gluing from the shared projective plane and allows two local densities. The profile calculation is exact, but there are more local states and parameters than in the line-star search.",
    "compute": "Take m planes of order 3 and n of order q=3^s, s≥2, m,n≥1, m+n≥4. Represent plane i by p+a u_i+b v_i over its subfield, with common basis vector p and separate branch directions; truncate to rank seven. Record hub presence and, for each order, counts of branches in excess ranks one and two. Local states are empty/off-hub point/off-hub line without the hub and hub/through-hub line/whole plane with it. For each fixed upper profile, multiply its local subflat counting polynomials at a common lower hub bit and extract the requested profile coefficient. For example, a whole plane of order v contributes 1+(v²−1)Y+(v²−1)Z without the hub and 1+(v+1)Y+Z with it. Use the all-whole profile for counts below the top.",
    "progress_signal": "Apply the subflat recurrence to proper profiles of rank at most six and the rank-seven top. For m,n≥6 the profile list stabilizes, so the gamma cubic can be computed symbolically. A certificate is an explicit (m,n,s), its cubic, and a negative discriminant."
  }
]
