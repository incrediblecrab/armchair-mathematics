[
  {
    "idea": "Test a projective geometry plus a line: first the rank-7 truncation of PG(5,q) ⊕ U₂,ₙ, then the untruncated PG(6,q) ⊕ U₂,ₙ, for prime powers q and n ≥ 3. Use PG(6,q) with m freely added points as a third perturbation.",
    "why": "The line families combine a fourfold limiting zero at −1 with only 19 or 24 flat types. The rank-7 case is especially cheap: for fixed q, one polynomial of degree at most four tests every line size.",
    "compute": "Use this common flag test throughout: for rank r, let f(T) count flags of proper ranks T, with f(∅)=1. Put β(T)=Σ_{U⊆T}(−1)^{|T|−|U|}f(U). By Theorem 4.9, H*(x)=(1+x)^{r−1}Γ(x/(1+x)²), where γ_j=[t^j]Γ is the sum of β([r−1]∖S) over nonconsecutive j-subsets S of [r−2]. Here count flags downward by pairs of factor ranks. A projective step k→i has Gaussian weight [k choose i]_q; a line step has weight n for 2→1 and 1 otherwise. Omit proper types at or above the truncation rank. For m free points use a Boolean factor, with step weight binom(k,i), and truncate to rank 7.",
    "progress_signal": "Put C(y)=Σ_j γ_j y^{⌊(r−1)/2⌋−j}. Its leading coefficient is positive, and each real zero is nonpositive and lifts to negative real zeros of H*. In ranks 6–8, an explicit tuple, C, and disc(C)<0 certify failure. At rank 7 the line enters each flag weight at most once, so isolate the negative intervals of the quartic-or-lower discriminant in n. At rank 9 use a square-free Sturm count on Γ instead."
  },
  {
    "idea": "Search the rank-7 and rank-8 Vámos block expansions, starting with the one-parameter rank-8 family.",
    "why": "These test nonrepresentable matroids with one exceptional block pair. Seven exact evaluations settle the rank-8 polynomial symbolically; the rank-7 version then allows four independently variable block sizes rather than just two equal pairs.",
    "compute": "Label the blocks A,B,C,D. In rank 7 take singleton capacity 3, ordinary pair capacity 5 and CD capacity 6, with block sizes N_i≥3. In rank 8 use capacities 4,6,8 respectively and sizes (n,n,4,4), n≥5. In both cases p(∅)=0, triples and the full set have capacity r, and rk(X)=min_J(p(J)+|X outside the blocks in J|). A flat profile has entries below singleton capacity or equal to the full block size; retain it exactly when adding one point in each nonfull coordinate, tested separately, raises rank. The downward weight b→a is ∏ᵢ binom(b_i,a_i). Use these weights in the flag test.",
    "progress_signal": "Each growing block contributes at most three individually selected points in rank 8 and two in rank 7. Thus n=5,…,11 recovers the rank-8 cubic C symbolically, and a 3×3×3×3 grid recovers the rank-7 cubic. Isolate negative discriminant intervals in n first; for rank 7 start with sizes (m,m,n,n), then release the equalities."
  },
  {
    "idea": "Search projective geometries with one flat deleted or with t hyperplanes of one pencil deleted. The rank-6 affine parallel-layer proposal is the pencil test with q+1−t surviving directions.",
    "why": "Both deletions change only the first factor of every flag count. In the rank-6 pencil case, at most four integer evaluations per field order decide all admissible pencil sizes.",
    "compute": "Write G(n,j)=[n choose j]_q for ambient vector dimension n. For deletion of a dimension-s flat, set N_j=G(n,j)−G(s,j); use rank r=n≥5 or truncate to r=7≤n. For deletion of t hyperplanes sharing a codimension-two space, use r=n≥6, prime q, 1≤t≤q−1, and N_j=G(n,j)−tG(n−1,j)+(t−1)G(n−2,j). For nonempty T={j₁<⋯<jₖ}⊆[r−1], f(T)=N_{j₁}∏_{i=2}^k G(n−jᵢ₋₁,jᵢ−jᵢ₋₁): every superspace of a surviving nonzero flat survives. The t=1 hyperplane case need only be tested once.",
    "progress_signal": "At rank 6 the pencil discriminant γ₁²−4γ₀γ₂ is at most quadratic in t. Test the endpoints and, for a convex quadratic with interior minimum, the integers bracketing its vertex. For single-flat deletion truncated to rank 7, fixing q and codimension n−s makes the cubic discriminant a polynomial of degree at most 24 in qⁿ; check its negative intervals for admissible powers."
  },
  {
    "idea": "Extend the complete-graph search to M(Kₙ), starting at n=10: K₉ can also be excluded exactly.",
    "why": "This is the cheapest increasing-rank search. The extra exclusion is evidence for the conjecture in this family, not a reason to stop at a fixed rank.",
    "compute": "Let c(b,k) be an unsigned Stirling number of the first kind and W_d=x+⋯+x^{d−1}, with W₁=0. Compute A₁=1, A_b=Σ_{k<b}c(b,k)W_{b−k}A_k, and Hₙ=Σ_{k≤n}c(n,k)A_k. These are Theorem 4.1 flag sums grouped by partition block count; the initial Möbius weight has no W factor. Extract Γ using r=n−1. Sliding coefficient sums give O(N³) integer operations for the polynomials through N.",
    "progress_signal": "The recurrence gives Γ₉(t)=40320+2055688t+10985234t²+7418160t³. Its signs at −∞, −1, −1/10 and 0 are −,+,−,+, certifying three distinct negative zeros. For n≥10 report n, Γₙ and the Sturm variations at −∞ and 0 for S=Γₙ/gcd(Γₙ,Γₙ′); a variation difference below deg(S) certifies failure."
  },
  {
    "idea": "Test pointed sums: PG(2,q) ⊕₂ PG(k,s) for k=3,4 and independent prime powers q,s; also test the parallel connection of PG(3,q) and U₄,ₙ retaining the shared point, n≥5.",
    "why": "Independent field orders vary the two sides without increasing the number of flat types. The deletion cases have just 23 and 29 types, and rank 6 needs only a quadratic discriminant.",
    "compute": "A parallel-connection type (a,b,e) records factor ranks and common-point membership; its rank is a+b−e. For the two projective 2-sums remove just the singleton shared-point flat: every larger flat containing it still spans it after deletion. Count flags downward by multiplying local subflat counts. In a projective factor of order Q, upper rank a and lower rank i, the counts for membership transitions 0→0, 1→0, 1→1 are [a choose i]_Q, Qⁱ[a−1 choose i]_Q, [a−1 choose i−1]_Q. A 0→1 step is impossible. In the uniform factor use binom(k(b)−e,k(j)−f) for an admissible lower type (j,f), where k(j)=j for j<4 and k(4)=n.",
    "progress_signal": "Search the rank-6 quadratic discriminant first and then the rank-7 cubic. In the retained-point uniform case each γ coefficient has bidegree at most (6,3) in (q,n), so a 7×4 interpolation grid followed by univariate sign isolation covers all n for each fixed q."
  },
  {
    "idea": "Test rank-7 truncations of U₄,ₘ ⊕ U₄,ₙ for m,n≥5 and of U₆,ₕ ⊕ Uₛ,ₛ for h≥7, s≥2.",
    "why": "One small computation covers two different departures from uniformity: two oversized rank-4 flats or one oversized hyperplane. Neither requires enumerating its points or computing uniform augmented polynomials separately.",
    "compute": "Use pairs of block-flat ranks with total rank at most six for proper flags. In a U_{c,N} block, the number of rank-b extensions of a fixed rank-a flat is binom(N−a,b−a) for b<c and 1 for b=c. Multiply the two block weights along each prescribed rank sequence to obtain f(T), then form C.",
    "progress_signal": "For fixed m in the first family or fixed s in the second, isolate the negative intervals of the cubic discriminant in the remaining size parameter and test them for integers. This also decides the unbounded tail; a finite size sweep does not."
  },
  {
    "idea": "Test PG(8,q) ⊕ V₈, where V₈ is the rank-4 Vámos matroid on four pairs with all pair unions except CD forbidden as bases.",
    "why": "This combines nonrepresentability with a fourfold limiting zero at −1. It costs more than the cubic searches because Γ can have degree six, but only 60 states are needed regardless of q.",
    "compute": "Use states (i,t), 0≤i≤9, with Vámos lower types t=B₀,B₁,B₂,B₃,U₃,₄,V₈. Let W(t,s) sum |μ(F,top)| over subflats of type s. Boolean rows are binomial rows; the last two rows in this order are (3,8,6,0,1,0) and (30,100,110,36,5,1). Initialize P(i,t) with q^{binom(i,2)}W(t,B₀). Add [i choose a]_q q^{binom(i−a,2)}W(t,s)(x+⋯+x^{d−1})P(a,s) over d=i−a+rk(t)−rk(s)≥2. Theorem 4.1 gives H*=P(9,V₈).",
    "progress_signal": "Test prime powers by the square-free Sturm deficit for Γ, retaining the exact q, polynomial and endpoint variations on a hit. For an all-q decision use signed subresultants in q and specialize exceptional parameter values separately. The limiting multiple root alone is not a hit."
  },
  {
    "idea": "Test rank-6 truncations of two projective spaces sharing a flat: take all projective points in (D⊕A) ∪ (D⊕B) over F_q, with positive dimensions d,a,b and d+a+b≥6.",
    "why": "This includes the two PG(3,q) spaces meeting at a point as (d,a,b)=(1,3,3). Varying the common dimension probes overlaps not covered by point sums, still with at most 56 proper types.",
    "compute": "Index a flat by its common-intersection dimension and its two projected dimensions. The number of lower (l,u,v) types in a fixed upper (k,i,j) flat is [k choose l]_q[i choose u]_q[j choose v]_q q^{(k−l)(u+v)}. Retain proper types with coordinate sum ≤5; use (d,a,b) for top counts but give the top rank 6. Multiply the counts down flag paths and form γ₁²−4γ₀γ₂.",
    "progress_signal": "At fixed q the discriminant has degree at most ten separately in qᵈ,qᵃ,qᵇ. Fixing d and b−a therefore allows one exact univariate sign test over every admissible a, rather than a bounded dimension sweep."
  },
  {
    "idea": "Test products of lines and projective planes: the rank-7 direct sum PG(2,q) ⊕ U₂,ₐ ⊕ U₂,ᵦ and the rank-6 truncation of m copies of U₂,ₐ plus n copies of PG(2,q).",
    "why": "The order-dual version of the first proposal gives no additional test: each factor lattice is self-dual. The repeated-factor version varies multiplicities as well as line size, while truncation keeps the flag calculation bounded.",
    "compute": "For prescribed proper ranks T={t₁<⋯<tₖ}, form a polynomial per factor by summing y₁^{d₁}⋯yₖ^{dₖ} over nondecreasing local rank sequences, weighted by their numbers of flags. On a line the only nonunit extension count is 0→1, of weight a or b. On a plane the weights for 0→1, 0→2 and 1→2 are q²+q+1, q²+q+1 and q+1. Extract the coefficient of ∏yᵢ^{tᵢ} in the product. For rank-6 truncation only orders through five in each factor polynomial minus 1 can contribute.",
    "progress_signal": "In rank 7, fix q and 3≤a≤b: the cubic discriminant has degree at most four in b. In rank 6, fix q,m≥2,n≥1 with q a prime power, and isolate the quadratic γ-discriminant's negative intervals as a polynomial in the integer line size a≥3."
  },
  {
    "idea": "Test rank-7 truncations of pencils of uniform pages: a lines and b planes through p, with u and v other points per page, respectively.",
    "why": "Line and plane pages consume different amounts of rank after p enters a flag. This supplies four independent integer parameters, at the cost of a larger flag transfer than for two-factor connections.",
    "compute": "Use independent coordinate directions over the rationals and columns p, eᵢ+tp (1≤t≤u), and fⱼ+tgⱼ+t²p (1≤t≤v), with a,b≥1, u≥2, v≥3 and a+2b≥7. For each flag sum over nondecreasing membership bits εᵢ for p. On a page of rank d with N other points, track nondecreasing selected counts kᵢ. Allow either local rank lᵢ=kᵢ+εᵢ<d or the full state (εᵢ,kᵢ,lᵢ)=(1,N,d). A step has weight binom(N−kᵢ₋₁,kᵢ−kᵢ₋₁). Combine pages subject to total rank εᵢ+Σ_pages(lᵢ−εᵢ) at each step.",
    "progress_signal": "Use the resulting f(T) to test the cubic discriminant. Since proper ranks are at most six, at most six pages can make a positive contribution to the last rank beyond p; binomial expansion in the page counts avoids enumerating all pages even for large a,b."
  },
  {
    "idea": "Test the rank-7 truncations of the cycle matroids of Kₐ,ᵦ, a,b≥6.",
    "why": "The family mixes four-cycle and forest intervals. Their local characteristic polynomials are not root certificates for H*, and the component-partition transfer makes this more expensive than the other cubic tests.",
    "compute": "A proper flat type is a multiset of mixed component sizes (i,j) with Σ(i+j−1)≤6. Count subflats inside a fixed proper flat by partitioning each component into mixed blocks and singletons; at most 12 vertices occur. For multiplicities mᵢⱼ using I left and J right vertices, the top-to-type count is (a)_I(b)_J divided by ∏ᵢⱼ (i!j!)^{mᵢⱼ}mᵢⱼ!, with falling factorials in the numerator. Use these downward counts in the flag test.",
    "progress_signal": "Only the first step down from the top depends on a,b. The cubic discriminant has degree at most 24 in each parameter, so fixing a and isolating its negative intervals decides every integer b≥6. Report the graph parameters, cubic and exact negative discriminant for any failure."
  }
]
