[
  {
    "idea": "Start with a projective geometry plus an n-point line: Tr₆(PG(5,q) ⊕ U₂,ₙ) for n≥2, then PG(6,q) ⊕ U₂,ₙ for n≥3, with q a prime power.",
    "why": "These combine a tunable parameter with a cheap exact test: only 16 and 24 flat types, respectively. As q grows at fixed n, the normalized limiting polynomials have a zero at −1 of multiplicity five and four, respectively. The question is how those roots split at finite q; the limits are not counterexamples.",
    "compute": "Count flags of proper rank pairs by descending from the ambient pair. The projective step i→a has weight G_q(i,a), the Gaussian binomial; the line step j→b has weight n for 2→1 and 1 otherwise. For rank r and flag counts f(J), set f(∅)=1 and β(B)=Σ_{J⊆B}(−1)^(|B|−|J|)f(J). The paper’s Theorem 4.9 gives Γ(t)=Σ_S β([r−1]∖S)t^|S| over subsets S of [r−2] with no consecutive elements, and H*(x)=(1+x)^(r−1)Γ(x/(1+x)²). Each flag uses the n factor at most once.",
    "progress_signal": "For the truncation, Γ=A+Bt+Ct² is affine in n, so isolate the negative intervals of B²−4AC, at most quadratic in n, and test all integers n≥2 at once for each q. For the untruncated product, use S=Γ/gcd(Γ,Γ′): a Sturm count on (−∞,0) below deg S certifies failure. Report the parameters, Γ, and the negative discriminant or endpoint variations."
  },
  {
    "idea": "Test two projective deletion families with the same flag calculation: rank-six truncation after deleting one subspace, and rank-seven deletion of a hyperplane pencil.",
    "why": "Only the smallest flat in a flag feels the deletion. Thus 32 or 64 flag counts suffice, even when the ground set is enormous. The single-subspace case (q,n,d)=(2,6,5) already gives a positive discriminant, 3542122404; that parameter need not be searched again.",
    "compute": "In F_q^n delete the points of a fixed d-space, 1≤d<n and n≥6, and truncate to rank six. The number of surviving k-flats for 1≤k≤5 is N_k=G_q(n,k)−G_q(d,k). Alternatively, in F_q^7 for prime q≥3 delete the hyperplanes v₆=i v₇ for 0≤i<m≤q−1; then N_k=G_q(7,k)−mG_q(6,k)+(m−1)G_q(5,k) for 1≤k≤6. In either case f({j₁<⋯<jₗ}) is N_{j₁} times the product of G_q(n−jᵢ,jᵢ₊₁−jᵢ), using n=7 for the pencil. Apply the flag transform.",
    "progress_signal": "For one deletion, at fixed q and codimension n−d the quadratic Γ-discriminant has degree at most 10 in q^n; isolate its negative intervals and test admissible powers. For the pencil, the cubic Γ-discriminant has degree at most four in m, so one exact sign decomposition tests every admissible m at fixed q. Test the actual degree if Γ drops degree."
  },
  {
    "idea": "Enlarge one line of PG(r−1,q), starting at r=5, by adding [e₁+tˢe₂] for 1≤s≤n over F_q(t).",
    "why": "This perturbs a projective family whose normalized roots coalesce at −1, but needs only three kinds of flats per rank. Two evaluations suffice to recover the dependence on the number of added points.",
    "compute": "Let P_k be a rational k-space not containing the marked line, E_k a rational k-space containing it, and B_k the span of one new point and a rational (k−1)-space disjoint from the line. Inside E_k the counts of P_j,E_j,B_j are G_q(k,j)−G_q(k−2,j−2), G_q(k−2,j−2), and n q^(2(j−1))G_q(k−2,j−1) for j≥1. Inside P_k only P_j occur, with count G_q(k,j). Inside B_k the P_j,B_j counts are G_q(k−1,j),G_q(k−1,j−1). Count descending flags and apply Theorem 4.9. All B-flats in one flag use the same new point, so H* is affine in n.",
    "progress_signal": "At r=5 write H*=a+bx+cx²+bx³+ax⁴. Its Γ-discriminant is b²−4a(c−2a). Recover a,b,c from n=1,2 at each q and test the resulting quadratic-or-lower discriminant for all integer n≥1; a negative value is an exact witness."
  },
  {
    "idea": "Search the asymmetric rank-six four-block matroids with block sizes (m,m,n,n), m,n≥4.",
    "why": "Unlike a product of symmetric geometries, this family distinguishes two unions of large blocks: A∪B is a hyperplane but C∪D spans. It tests that asymmetry with a quadratic Γ and at most 625 occupancy types.",
    "compute": "Use block capacity f equal to 0 on ∅, 4 on singletons, 5 on pairs other than CD, and 6 otherwise. The occupancy rank is R(u)=min_J(f(J)+Σ_{i∉J}u_i). Enumerate u_i∈{0,1,2,3,N_i}; retain u if adding one element in each nonfull coordinate separately raises rank. A flag extension u→v has multiplicity ∏ᵢ binom(N_i−u_i,v_i−u_i). Use these weights for the flag transform. Before a block becomes full it contributes degree at most three in its size, and the jump to full has weight one.",
    "progress_signal": "For Γ=A+Bt+Ct², the integer-valued discriminant B²−4AC has degree at most 12 in each parameter. The grid {4,…,16}² determines it exactly. At fixed m, isolate its negative intervals in n; any admissible integer in one gives a certificate, not just a numerical root plot."
  },
  {
    "idea": "Test the balanced rank-seven products Tr₇(PG(3,q) ⊕ U₄,ₙ), n≥5, and PG(2,q) ⊕ PG(3,s), with independent prime powers q,s.",
    "why": "These pit two independently variable flag distributions against each other while retaining only 23 and 20 types, respectively. Both give a cubic test; neither requires assuming that dual Chow polynomials multiply under direct sum.",
    "compute": "Count proper flags by rank pairs, starting from the ambient pair and multiplying the two descending subflat counts. A projective factor uses G_q(i,a). In U₄,ₙ use binom(i,a) for i<4, binom(n,a) for a<4=i, and 1 for equality. In the truncated case keep only proper ranks below seven. Apply Theorem 4.9. For the truncation each Γ coefficient has degree at most six in q and three in n, so a 7-by-4 interpolation grid suffices.",
    "progress_signal": "Specialize one field order and isolate the negative intervals of disc(Γ) in the other parameter. Check integers n≥5 or prime powers s as appropriate. For a genuine cubic, a negative discriminant is necessary and sufficient; report the two parameters and the exact cubic."
  },
  {
    "idea": "Decide the entire one-parameter family Tr₇(M(K_n)), n≥8.",
    "why": "This is the cheapest opportunity to close an infinite family: 13 small evaluations determine every Γ coefficient for all n. The n=8 case and the large-n limit both support the conjecture, so an intermediate parameter is the relevant target.",
    "compute": "A proper flat is a partition of rank at most six. For J={j₁<⋯<jₗ}⊆[6], set j₀=0 and f(J)=∏ᵢ S(n−jᵢ₋₁,n−jᵢ), with S a Stirling number of the second kind. Use the flag transform. Each cubic Γ coefficient has degree at most 12 in n because S(a,a−h) has degree 2h in a; interpolate at n=8,…,20.",
    "progress_signal": "Isolate the real roots of the discriminant polynomial and check its negative intervals for integers n≥8, handling degree drops separately. As a calibration, Γ₈=5040+147518t+416724t²+85680t³ has alternating signs at −∞,−1,−1/10,0. If no admissible integer fails, the whole truncation family is excluded."
  },
  {
    "idea": "Glue projective 3-spaces of unequal orders at a point and truncate to rank six.",
    "why": "This introduces three distinct line Möbius magnitudes, 1, q and Q, without increasing the rank or the number of flat types. It is a less symmetric test than a direct sum, at the cost of one additional type coordinate.",
    "compute": "Put Q=q^k, k≥2. In F_Q^7 take the F_q-rational points on coordinates (e₀,e₁,e₂,e₃) and all F_Q-points on (e₀,e₄,e₅,e₆), counting [e₀] once. A proper type (i,j,h) records the side ranks and whether it contains the common point; its rank is i+j−h<6. Inside (a,b,c) its count is q^((c−h)(i−h))Q^((c−h)(j−h))G_q(a−c,i−h)G_Q(b−c,j−h), zero for incompatible indices. Start descending flags at (4,4,1) and apply the flag transform.",
    "progress_signal": "Compute the quadratic Γ-discriminant D(q,Q). At fixed q, isolate its negative intervals in Q and intersect them with Q=q^k, k≥2. This tests all extension degrees for that q; a hit supplies an explicit vector matroid and a negative integer discriminant."
  },
  {
    "idea": "Truncate to rank seven a book of m projective 3-spaces with their common line removed, for prime powers q and m≥3.",
    "why": "Same-rank flats can have different chain counts, and q and m tune within-page and between-page choices separately. The more involved flat classification pays off because one fixed-q calculation covers all page counts.",
    "compute": "Take V=D⊕U₁⊕⋯⊕U_m with all summands two-dimensional over F_q; retain the points of each D⊕U_i outside D. A flat type (d,a,b) records its dimension in D and its counts of one- and two-dimensional page projections. Its rank is d+a+2b; exclude (d,0,0) for d>0. The number of (e,c,h) subflats is G_q(d,e)q^((d−e)(c+2h))[y^c z^h](1+y)^a(1+(q+1)y+z)^b. Count descending flags of ranks 1 through 6 from the ambient type (2,0,m), then apply Theorem 4.9.",
    "progress_signal": "Only the first descent depends on m, with degree at most six. The cubic Γ-discriminant therefore has degree at most 24 in m. Isolate negative intervals at fixed q and check integer m≥3, checking lower-degree specializations separately."
  },
  {
    "idea": "Use one recurrence for cyclic Dowling matroids Q_r(C_m), r≥5 and m≥3, and for untruncated braid matroids via m=1.",
    "why": "One state per corank makes this the cheapest broad rank sweep. The ordinary braid case M(K_n) is Q_{n−1}(C₁), so it needs no separate implementation. The genuine computation at (r,m)=(5,3) gives Γ=280(13+76t+22t²), with positive quadratic discriminant after removing the scalar.",
    "compute": "Use the vectors e_i and e_i−ω^a e_j, i<j and 0≤a<m, for a primitive mth root ω. Set W(i,k)=[u^k]∏_{j=0}^{i−1}(u+1+jm), b_d=x+⋯+x^(d−1), b₁=0. Theorem 4.1 and the Dowling upper intervals give T₀=1, T_i=Σ_{k<i}W(i,k)b_{i−k}T_k, and H*_r=Σ_{k≤r}W(r,k)T_k. Keep m symbolic at small ranks; specialize before using Sturm at larger ranks.",
    "progress_signal": "At ranks five through seven, isolate the negative intervals of the actual quadratic or cubic Γ-discriminant in m. At higher rank report a square-free Sturm deficit for an explicit (r,m). For the braid specialization, start beyond K₈, whose cubic already has three certified negative roots."
  },
  {
    "idea": "Search rank-seven transversal matroids on the seven Fano line supports with two multiplicities m,n≥4.",
    "why": "This tests a non-product incidence pattern: four supports fill one hyperplane while the other three jointly span. It is more expensive than the projective tests, but the matching calculation has only seven right-hand vertices and the orbit space does not grow with m,n.",
    "compute": "On residues modulo 7 use supports L_i={i,i+1,i+3}, with N_i=m copies if 0∈L_i and n otherwise. Independence is matchability to distinct residues. Enumerate c_i∈{0,1,2,N_i}; compute rank by matching with min(c_i,3) copies and keep c exactly when adding one copy of any nonfull type raises rank. Weight flag extensions c→d by ∏ᵢ binom(N_i−c_i,d_i−c_i). Each support contributes at most two degrees in its multiplicity before filling, so the grid m=4,…,10 and n=4,…,12 determines every flag count.",
    "progress_signal": "Recover the cubic Γ exactly. For fixed m, isolate the negative intervals of its discriminant in n rather than stopping at the interpolation grid. An admissible pair and its negative discriminant certify failure; a nonnegative slice excludes only that slice."
  },
  {
    "idea": "Sweep cycle matroids of complete bipartite graphs K_{p,q}, 3≤p≤q.",
    "why": "At fixed p only O(q) quotient types occur, making long unbalanced graphs accessible. The balanced seed K₃,₃ supports the conjecture: Γ=31+357t+175t² has discriminant 105749.",
    "compute": "A quotient state (a,b,c) is K_{a,b} joined to a c-clique. Connected partition blocks are red singletons, blue singletons, or blocks meeting the clique or both colors. For target (i,j,k), the multiplicity is binom(a,i)binom(b,j)(a−i)!(b−j)!c! times [u^(a−i)v^(b−j)w^c](exp(u+v+w)−exp(u)−exp(v)+1)^k/k!. These are finite coefficient extractions. For state s of rank r, compute H(s)=(−x)^r−Σ_t N(s,t)(−1)^d(1+x+⋯+x^d)H(t), over strict rank drops d=r−r(t), with rank-zero value 1.",
    "progress_signal": "Extract Γ for (p,q,0) and count negative roots of its square-free part by Sturm. Record the first (p,q) whose count is below the square-free degree, together with Γ and the endpoint variations."
  },
  {
    "idea": "Search mixed-length theta graphs with a paths of length two and b paths of length three between the same terminals, a,b≥2.",
    "why": "The ratio a:b tunes the mix of 4-, 5-, and 6-cycles. Contractions stay tractable, although the polynomial degree grows with both parameters and a finite sweep does not settle the family.",
    "compute": "Record distinct or merged terminals and counts c_i of remaining paths or cycles of lengths i=1,2,3. Expand ∏ᵢ(Σ_{k=0}^i binom(i,k)z_k)^{c_i}; a monomial records how many paths retain k edges. Distinct terminals stay distinct exactly when none retains zero edges. For merged terminals discard outcomes with a one-edge cycle, since the contracted set was not a flat. Collect coefficients by quotient type and use the graph recurrence above with rank 1_{distinct}+c₂+2c₃.",
    "progress_signal": "Check the independent constant-term identity H*(0)=2^a·3^b−2^b before root testing. For a witness report a,b, the square-free part of H*, and a Sturm variation drop on (−∞,0) smaller than its degree."
  }
]
