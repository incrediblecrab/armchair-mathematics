[
  {
    "idea": "Start with paving matroids on F_q² whose large hyperplanes are polynomial graphs.",
    "why": "This gives a difference of two known real-rooted polynomials at almost no computational cost. At maximum graph density their leading terms in q cancel coefficientwise, making that boundary especially worth testing.",
    "compute": "For prime q≥r≥6, take the first m degree-≤r−2 polynomials in lexicographic coefficient order, 1≤m≤q^(r−1). Declare an r-set a basis unless it lies on a selected graph. Distinct graphs meet in at most r−2 points. Writing P_r(n)=H*_{U_{r,n}}, summing the change in interval Möbius numbers over the selected graphs gives H=P_r(q²)−mP_r(q). At r=6 write H=(1+x)^5(A+Bt+Ct²), t=x/(1+x)². Then Δ=B²−4AC is at most quadratic in m.",
    "progress_signal": "For each q, test both endpoints and the feasible integers bracketing any interior quadratic minimum. Report (q,m,A,B,C,Δ) if Δ<0: by gamma positivity this certifies nonreal zeros. If the minimum is nonnegative, every m at that q is cleared. At higher rank use a square-free Sturm count."
  },
  {
    "idea": "Test a projective geometry plus a disjoint long line, both before and after truncation.",
    "why": "PG(6,q) ⊕ U_{2,m} has a specific collision to probe: at fixed m, four roots of the normalized polynomial coalesce at −1 as q tends to infinity. The finite-q splitting, not the limiting multiplicity, is the test. The rank-six truncation of PG(5,q) ⊕ U_{2,m} gives a cheaper quadratic test.",
    "compute": "Use flat types (i,b) for geometry dimension and line rank. Let Z_uv count v-flats above a fixed u-flat. From (i,b) to a comparable (j,c) this is the Gaussian binomial [k−i choose j−i]_q, multiplied by m only for (b,c)=(0,1), where k=7 or 6 is the geometry's vector dimension. For truncation keep i+b<6 and append one top. Put W_uv=(−1)^d(Z⁻¹)_uv for rank gap d, and K_uv=W_uv(x+⋯+x^(d−1)) for d≥2, zero otherwise. Incidence inversion gives H=(W(I−K)⁻¹)_{bottom,top}. These are only 24 and 16 states, respectively.",
    "progress_signal": "For rank six, H is affine in m, so minimize its gamma discriminant over integers m≥2. For rank nine, extract G from H=(1+x)^8G(x/(1+x)²). Report q, m≥3, G, and the Sturm variations at −∞ and 0 for S=G/gcd(G,G′) if their difference is below deg S. This detects a nonreal pair even close to the collision."
  },
  {
    "idea": "Merge parallel affine slices and retained directions in a two-dimensional quotient into one search.",
    "why": "These are the same restriction in different coordinates: normalizing a retained projective point gives (1,u,s) with s in the chosen set of directions. The gamma coefficients are affine in the number of slices, even when the geometry is truncated.",
    "compute": "Over F_p, p prime, keep points of F_p^n projecting onto one of h directions (1,s), 0≤s<h, with 2≤h≤p. Use full rank r=n≥6 or truncate to r=7≤n. Write [a:j] for a Gaussian binomial at p. The rank-j flat count is N_j=[n:j]−(p+1−h)[n−1:j]+(p−h)[n−2:j]. Every superspace of a surviving nonzero flat survives. Thus for proper ranks T={j₁<⋯<jₖ}, f(T)=N_{j₁}∏_{i=2}^k[n−jᵢ₋₁:jᵢ−jᵢ₋₁], with f(∅)=1. The flag test used here and below is β(D)=Σ_{T⊆D}(−1)^(|D|−|T|)f(T); by Theorem 4.9, G(t)=Σ_S β({1,…,r−1}∖S)t^|S| over nonconsecutive S⊆{1,…,r−2}, and H*=(1+x)^(r−1)G(x/(1+x)²).",
    "progress_signal": "At r=6 minimize the quadratic gamma discriminant over integer h. At r=7 the cubic discriminant is at most quartic in h; for fixed p,h it also has degree at most 24 in Y=p^(n−2). Isolate its negative intervals and check for admissible integer h or powers Y, respectively. A hit supplies the parameters, G, and a negative integer discriminant."
  },
  {
    "idea": "Glue two projective geometries along a line, with and without deletions on that line.",
    "why": "The unpunctured rank-seven case has only one field parameter. In the rank-six case every deleted point removes just one atom, so one quadratic minimization tests all allowed deletion counts.",
    "compute": "Use vector dimensions (4,5) with overlap dimension 2 for rank seven, or (3,5) with the same overlap for rank six. A flat type (a,b,c) records the two dimensions modulo the overlap and the common intersection dimension. Its count of subflats of type (i,j,k) is [a:i][b:j][c:k]q^((i+j)(c−k)). Multiply these counts down prescribed ranks for the flag test. In rank six delete the points spanned by e₁+s e₂, 0≤s<m≤q−1, from the common line over prime q. Only flags visiting rank 1 change: subtract m times the flag count above one such atom, computed in the quotient with component dimensions (2,4) and overlap dimension 1.",
    "progress_signal": "For the unpunctured family, isolate the negative intervals of the cubic gamma discriminant as a polynomial in q and check them for prime powers. For the punctured family, minimize the quadratic gamma discriminant over 1≤m≤q−1 at each q. Report the top dimensions, q, m if applicable, and the exact gamma polynomial and discriminant."
  },
  {
    "idea": "Use one paired-subspace computation for projective 2-sums and point-glued truncations.",
    "why": "The two field orders vary independently. Deleting the shared point removes exactly its atom; retaining it and truncating instead changes which proper ranks contribute. The same small table tests both operations without treating the powers-of-two realizations as separate 2-sum families.",
    "compute": "Take the parallel connection of projective geometries of vector dimensions (a,b) and orders (q,s) at p. For 2-sums delete p and use (3,4) or (4,4). For retained-point truncations use (4,4;6), (5,4;7), or (5,5;7), with the last entry the truncated rank. A type (e,i,j) records containment of p and the two dimensions modulo p; its original rank is e+i+j. Inside it, the multiplicity of a coordinatewise lower type (f,k,l) is [i:k]_q[j:l]_s q^((e−f)k)s^((e−f)l). Omit (1,0,0) only for deletion. Descend from (1,a−1,b−1) through the requested proper ranks and apply the flag test.",
    "progress_signal": "Start with the (3,4) 2-sum, whose gamma discriminant is quadratic in the gamma coefficients and needs only 23 types. Then test the rank-seven cubics. At fixed q, isolate negative discriminant intervals in s and intersect them with the admissible field orders, including powers of two or s=q^m for the specified vector realizations."
  },
  {
    "idea": "Truncate a projective geometry with one flat deleted to rank seven.",
    "why": "A single computation at fixed field order and deletion codimension can decide every ambient dimension. Removing a flat changes the first rank count in a flag without changing its extension counts.",
    "compute": "Delete all points of a w-dimensional vector subspace of F_q^n and truncate to rank seven, n≥7 and 0≤w<n. Use the same flag test and extension product as for slices, now with N_j=[n:j]_q−[w:j]_q. At fixed q and codimension c=n−w, substitute Y=q^n and q^w=Y/q^c. Each proper flag count has degree at most six in Y, so the cubic gamma discriminant has degree at most 24.",
    "progress_signal": "Isolate the negative-sign intervals in Y over the rationals. A contained power q^n with n≥max(7,c) gives an explicit matroid and exact negative discriminant; if there is none, the entire fixed-(q,c) subfamily is cleared. Avoid repeating hyperplane deletions already tested as slice endpoints."
  },
  {
    "idea": "Search complete graphic matroids M(K_n) starting at n=9.",
    "why": "This is the cheapest increasing-rank search. K₈ is already an exact positive control: its gamma polynomial 5040+147518t+416724t²+85680t³ has signs −,+,−,+ at −10, −1, −1/10, 0, proving that all three roots are negative.",
    "compute": "Let c(a,b) be the unsigned Stirling number of the first kind, the total absolute Möbius weight of coarsenings from a blocks to b. Set J_d=x+⋯+x^(d−1), B₁=1, and B_a=Σ_{b=1}^{a−2}c(a,b)J_{a−b}B_b. Then H_n=Σ_{a=1}^n c(n,a)B_a. Extract G_n from H_n=(1+x)^(n−2)G_n(x/(1+x)²).",
    "progress_signal": "For S=G_n/gcd(G_n,G_n′), report n, G_n, and exact Sturm variations if V(−∞)−V(0)<deg S. Equality clears that n, not the infinite family."
  },
  {
    "idea": "Restrict the rank-six polynomial evaluation geometry by forbidding prescribed roots.",
    "why": "Forbidding many roots strongly reduces the surviving point count while retaining most higher-dimensional flats. This gives a different perturbation from deleting a single flat or a pencil of hyperplanes.",
    "compute": "In F_q[t] of degree <6, q prime and q≥7, keep projective points [f] with f(a)≠0 for 0≤a<m≤q−1. A subspace not contained in any deleted hyperplane is spanned by its retained points: otherwise at most m+1≤q proper subspaces would cover it. Inclusion-exclusion gives N_j=Σ_{s=0}^{6−j}(−1)^s binom(m,s)[6−s:j]_q. Use the full subspace extension counts above each surviving flat and the rank-six flag test.",
    "progress_signal": "For fixed q the gamma discriminant has degree at most ten in m. Isolate its negative intervals and test for integers in [1,q−1], prioritizing m≥3 to avoid single-hyperplane and two-direction-deletion overlaps. Report q,m,G and the exact discriminant for any hit."
  },
  {
    "idea": "Merge partially marked cyclic Dowling geometries with the rank-seven one-coordinate-deletion truncations.",
    "why": "Deleting coordinate elements produces different upper intervals at the same rank. Group order remains a symbolic parameter, though counting block transitions costs more than the Gaussian-binomial searches.",
    "compute": "Use e₁,…,e_k and all e_i−ω^a e_j, i<j, 0≤a<m, with ω a primitive mth root. Start a flag with n free blocks, k marked. At a proper jump choose a zero part, disallowing a singleton unmarked block, and partition the remaining blocks into s groups. From b old blocks with z sent to zero, the phase multiplicity is m^(b−z−s). If the zero part is nonempty all s new blocks are marked; otherwise mark every group except unmarked singletons. Aggregate by (s,number marked), at rank n−s. This counts flags for the full geometries and, by visiting only ranks 1 through 6, for rank-seven truncations with k=n−1.",
    "progress_signal": "Start at full rank six with 1≤k≤6 and m≥3. For each k, isolate the negative intervals of the quadratic gamma discriminant as a polynomial in m. Use the cubic test for rank-seven truncations, including m=2, and square-free Sturm counts at higher ranks."
  },
  {
    "idea": "Keep uniform matroids, including free matroids, only as an exact implementation control.",
    "why": "Corollary 6.11 settles the entire uniform family. Nonnegative coefficients and positive constant term make every zero strictly negative at positive rank; rank zero gives 1. Searching larger uniform or Boolean lattices cannot produce a counterexample.",
    "compute": "For r≥1, Proposition 6.9 gives P_r(n)=binom(n−1,r−1)+Σ_{j=0}^{r−2}binom(n,j)binom(n−j−1,r−j−1)A_j(x)(x+⋯+x^(r−j−1)), with A_j the Eulerian polynomial and A₀=1. This also supplies both inputs to the paving search.",
    "progress_signal": "Require the general incidence calculation to reproduce P_r(n), and P_r(r)=A_r in the Boolean case. A mismatch is a computation error, not evidence against the conjecture."
  }
]
