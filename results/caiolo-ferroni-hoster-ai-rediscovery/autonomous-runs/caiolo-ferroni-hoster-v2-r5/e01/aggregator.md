[
  {
    "idea": "Test rank-7 truncations of four lines U_{2,n₁} ⊕ ⋯ ⊕ U_{2,n₄}, with independently variable integers nᵢ ≥ 2.",
    "why": "Five small computations determine the polynomial for every size tuple, including highly unequal line sizes. In any flag, a block either never visits rank one or chooses exactly one of its nᵢ points. The flag counts are therefore symmetric and affine in each nᵢ separately.",
    "compute": "Use this flag test throughout: for rank r, let I={1,…,r−1}, let f(T) count flags with internal ranks T, and set β(T)=Σ_{U⊆T}(−1)^{|T|−|U|}f(U). Theorem 4.9 gives G(t)=Σ_S β(I∖S)t^{|S|}, over subsets S⊆{1,…,r−2} with no consecutive entries, and H*(x)=(1+x)^{r−1}G(x/(1+x)²). Here count flags through block ranks 0,1,2, skipping total rank 7 before the top. Compute G_j with j blocks of size 3 and the others of size 2. Recover G=Σ_{k=0}⁴ e_k(n₁−2,…,n₄−2) Σ_{j=0}ᵏ(−1)^{k−j} binom(k,j)G_j.",
    "progress_signal": "For each ordered triple n₁≤n₂≤n₃, isolate the negative intervals of disc_t(G) in n₄; its degree is at most four. An integer n₄≥n₃ in such an interval, the specialized cubic, and its negative discriminant certify failure."
  },
  {
    "idea": "Test PG(6,q) ⊕ U_{2,n}, starting with n=q²+1 and then allowing n≥3 to vary independently.",
    "why": "There are only 24 dimension pairs. As q,n grow, H*/(q²¹(n−1)) tends to (1+x)⁴[(1+x)⁴+13x(1+x)²+15x²]. The four roots meeting at −1 identify a specific place to look for nonreal splitting; the limit itself is not a witness.",
    "compute": "For 0≤i≤7, 0≤j≤2, compute hᵢⱼ=1+Σ [i:a]_{1/q}[j:b]_{1/(n−1)} J_d hₐᵦ over a≤i, b≤j, d=i+j−a−b≥2. Here [i:a]_u is a Gaussian binomial and J_d=x+⋯+x^{d−1}. This is the Möbius-weighted penultimate-flat recurrence normalized by the bottom-to-top Möbius number. Extract G from h₇₂=(1+x)⁸G(x/(1+x)²).",
    "progress_signal": "On the diagonal, isolate sign changes of the principal minors of the Hermite matrix of G in 1/q; off the diagonal, fix q and isolate in n. A negative minor at an admissible parameter certifies nonreal roots. Use the actual degree of the specialized G."
  },
  {
    "idea": "Add n free points to PG(6,q): truncate PG(6,q) ⊕ U_{n,n} to rank 7.",
    "why": "At n=0 the normalized limiting polynomial is (1+x)⁶, a sixfold collision. Adding free points provides an independent perturbation. For each q, seven evaluations suffice to test every integer n≥0.",
    "compute": "Count flags downward from the untruncated dimension pair (7,n), using only proper ranks i+j≤6. Inside (a,b), the number of (i,j) subflats is [a:i]_q binom(b,j). Apply the flag test to obtain the cubic G. Only the first downward transition depends on n, through binom(n,j) with j≤6, so interpolate each coefficient exactly from n=0,…,6.",
    "progress_signal": "At fixed prime power q, isolate the negative intervals of disc_t(G) in n, of degree at most 24. This covers the suggested transition scales n≈qᵏ without relying on asymptotics. Report q, an integer n, G, and its negative discriminant."
  },
  {
    "idea": "Test mixed-field point gluings: PG(3,q) ⊕₂ PG(3,s), and the parallel connection of PG(2,q) and PG(3,s) retaining the common point p.",
    "why": "One containment table handles both deletion and retention of p. The rank-7 two-sums include q=2 and odd s, where incompatible projective restrictions prevent representation over any single field. The rank-6 retained-point case is cheaper still.",
    "compute": "Use type (a,b,h), where h indicates membership of p and the side dimensions are a+h,b+h. The rank is a+b+h. Inside (a,b,h), the number of coordinatewise smaller (i,j,k) flats is [a:i]_q[b:j]_s q^{(h−k)i}s^{(h−k)j}. For the two-sum delete exactly type (0,0,1): every larger flat through p still spans p after deletion. Compute flags and G on the remaining 31 types, or on all 24 types for the retained-point case.",
    "progress_signal": "Fix one field order and isolate the discriminant in the other, starting with q=2. A negative cubic discriminant for the two-sum or quadratic discriminant for the parallel connection, at two explicit prime powers, certifies failure."
  },
  {
    "idea": "Use one 64-flag computation for three rank-7 restrictions: delete a projective flat before truncating, retain parallel affine slices, or delete hyperplanes with normals on a conic.",
    "why": "In all three families, once the smallest nonempty flat is chosen, every extension of the required proper rank is present. Only the first-flat counts change, so the three searches share the same exact computation without producing the same matroids.",
    "compute": "For T={i₁<⋯<iₖ}, use f(T)=N_{i₁}∏_{j=2}ᵏ[d−iⱼ₋₁:iⱼ−iⱼ₋₁]_q, with f(∅)=1 and invalid Gaussian indices zero. For projective points outside an s-space in dimension d≥8, truncated to rank 7, N_i=[d:i]_q−[s:i]_q, 1≤s≤d−2. For m slices a=0,…,m−1 in AG(6,q), take d=7, q prime, 2≤m≤q, and N_i=m q^{6−i}[5:i−1]_q+q^{2(7−i)}[5:i−2]_q. For d=7 and deleted hyperplanes with normals (1,t,t²,0,…,0), 0≤t<m, use N_i=[7:i]_q−m[6:i]_q+binom(m,2)[5:i]_q−binom(m−1,2)[4:i]_q, for primes q≥5 and 3≤m<q.",
    "progress_signal": "Apply the flag test and isolate the cubic discriminant. At fixed q its degree in m is at most four for slices and eight for conic normals. For flat deletion fix q and d−s, isolate in qᵈ, and require an admissible power in a negative interval."
  },
  {
    "idea": "Test rank-6 Vámos-type matroids with blocks A,B of size m and C,D of size n, for m,n≥4.",
    "why": "Different rank-five hyperplanes contain different combinations of rank-three blocks and lines. The two block sizes vary their flag contributions independently, while the flat table has at most 144 types.",
    "compute": "On block labels put v(∅)=0, v(singleton)=2, v(CD)=4, v(other pair)=3, and v(S)=4 for |S|≥3. For block counts z use r(z)=min_S(v(S)+|S∩{A,B}|+Σ_{i∉S}zᵢ). Each flat coordinate is below its block rank (3,3,2,2) or equals its full size. Keep u exactly when adding one element in every nonfull coordinate raises rank. A u-flat contains ∏ᵢ binom(uᵢ,wᵢ) flats of retained type w≤u. Use these counts in the flag test.",
    "progress_signal": "For G=a+bt+ct², isolate the negative intervals of b²−4ac in n at fixed m. An integer pair in such an interval and the three specialized coefficients suffice; a negative interval containing no admissible integer does not."
  },
  {
    "idea": "Extend the complete-graph search to M(K_n) for n≥9.",
    "why": "This is the cheapest high-rank sweep: only the number of partition blocks matters. K₈ is already excluded exactly: its G=5040+147518t+416724t²+85680t³ has signs −,+,−,+ at −5,−1,−1/4,0, respectively.",
    "compute": "Let c(b,k) be an unsigned Stirling number of the first kind, the total absolute Möbius weight of k-block coarsenings of a b-block partition. Set T₁=1 and T_b=Σ_{k<b}c(b,k)J_{b−k}T_k, with J₁=0. Then H*_n=Σ_{k=1}ⁿc(n,k)T_k. Extract G using exponent n−2. Prefix sums for multiplication by J_d give all cases through N in O(N³) integer operations.",
    "progress_signal": "For Q=G/gcd(G,G′), compare deg Q with its Sturm count on (−∞,0). A deficit, accompanied by n, G and the endpoint sign lists, certifies failure; equality excludes that n even with repeated roots."
  },
  {
    "idea": "Truncate PG(2,q) ⊕ PG(3,s) to rank 6, varying the two field orders independently.",
    "why": "At s=2 there are 15(q²+q+1) proper flats whose interval to the top has reduced characteristic polynomial y²−7y+14. This gives a tunable source of nonreal interval roots, but only the whole-lattice polynomial decides the conjecture.",
    "compute": "Start flags at the original top (3,4) and allow only internal pairs (i,j) of total rank 1 through 5. The number of (i,j) subflats of (a,b) is [a:i]_q[b:j]_s. The flag test yields the exact quadratic G without computing each truncated top interval separately.",
    "progress_signal": "First isolate disc_t(G(q,2)) on the entire q-axis, then vary s. Require a prime power in a negative interval and report the specialized G, not the interval polynomial y²−7y+14."
  },
  {
    "idea": "Glue projective geometries along a common line: test two PG(3,q)'s, the rank-7 truncation of PG(3,q) with PG(5,q), and rank-6 truncations of m≥5 projective planes sharing that line.",
    "why": "The same flat count covers all three. Lines inside a side have q+1 points, while a line joining points on different sides outside the overlap has only two. The many-plane version varies the multiplicity of these configurations without enlarging its proper-type table.",
    "compute": "Use ambient space W⊕⊕ᵢVᵢ with dim W=2 and retain the points in the union of W⊕Vᵢ. A flat type (t,a₁,…,aₘ) records the intersection dimension in W and the private quotient dimensions. Its number of subflats (u,b₁,…,bₘ) is [t:u]_q q^{(t−u)Σbᵢ}∏ᵢ[aᵢ:bᵢ]_q. Start from private dimensions (2,2), (2,4), or (1,…,1), respectively. Count flags using only internal ranks below the target rank. For m planes, compress the private coordinates to their active count l: selecting k active children gives binom(l,k), leaving just 15 proper types.",
    "progress_signal": "For the two-side cases, isolate the quadratic or cubic gamma discriminant in q. For many planes fix q and isolate the quadratic gamma discriminant in m. A negative specialization must occur at an admissible field order and, where applicable, integer plane count."
  },
  {
    "idea": "Partially complete AG(6,q) at infinity by retaining the projective points of a k-space L in the hyperplane at infinity W, for 1≤k≤5.",
    "why": "Unlike the first-flat-only restrictions, this construction has flags that stay at infinity for several steps before entering the affine part. There are only five univariate searches, each with at most 20 types.",
    "compute": "For L⊂W⊂V of dimensions k,6,7, index a subspace by its dimension increments u=(u₁,u₂,u₃) along the filtration. Keep exactly u₃=1 or u₂=u₃=0. Inside a parent v, the number of children of type u≤v is q^{Σ_{i<j}(vᵢ−uᵢ)uⱼ}∏ᵢ[vᵢ:uᵢ]_q. Count flags down from (k,6−k,1) and form the gamma cubic G_k.",
    "progress_signal": "Isolate every negative interval of disc_t(G_k) in q, including the unbounded tail. An explicit prime power in one gives a certificate; nonnegativity on q≥2 excludes that k for every field order."
  },
  {
    "idea": "Test the rank-6 bicircular matroid of a thickened K_{3,3}: give the six cycle edges multiplicity m and the three opposite-vertex edges multiplicity n, with m,n≥2.",
    "why": "Adjacent cycle bundles and disjoint matching bundles affect different flag ranks. This is a more expensive initial enumeration than the geometric families, but 28 evaluations determine the entire two-parameter gamma polynomial.",
    "compute": "Encode each bundle by 0, 1 or full. Compute rank as 6 minus the number of tree components, including isolates and representing a full bundle by two edges. Keep a type iff adding a copy in any nonfull bundle raises rank. For child A≤B, multiply the bundle sizes over positions with A=1 and B=full to get the containment count. Use the flag test. Each bundle size enters a flag weight at most once, so each coefficient of G has bidegree at most (6,3); interpolate on m=2,…,8 and n=2,…,5.",
    "progress_signal": "For fixed n isolate the negative intervals of the quadratic gamma discriminant in m. At a candidate integer pair, recompute the three coefficients directly from the flat table and report their negative discriminant."
  }
]
