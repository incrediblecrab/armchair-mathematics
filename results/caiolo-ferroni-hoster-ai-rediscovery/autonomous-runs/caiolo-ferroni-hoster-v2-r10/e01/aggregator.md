[
  {
    "idea": "Test the fourfold limiting root in M = U(2,n) ⊕ PG(6,q), with n ≥ 3 and q a prime power. This includes PG(1,m) ⊕ PG(6,q) at n = m+1.",
    "why": "This family has a specific reason to look for failure: as n and q grow, the normalized H* develops a fourfold zero at −1. Two independently adjustable parameters govern its splitting, and only 24 states are needed to test finite instances.",
    "compute": "Put w_d = x+⋯+x^(d−1), w_1 = 0, and W_0=(1), W_1=(1,1), W_2=(n−1,n,1), indexed from zero. For 0≤i≤2, 0≤j≤7, compute h_ij = W_i[0]q^binom(j,2) + Σ W_i[a] [j choose b]_q q^binom(j−b,2) w_d h_ab over a≤i, b≤j, d=i+j−a−b≥2. Write h_27=(1+x)^8 G(x/(1+x)^2). Form the 4-by-4 Hermite matrix of the monic quartic z^4 G(1/z)/G(0) using Newton sums.",
    "progress_signal": "A finite pair (n,q), its exact G, and one negative principal minor certify failure. At fixed q, isolate the signs of all 15 principal minors in n to cover every line size; the limiting multiple root alone certifies nothing."
  },
  {
    "idea": "Merge rank-six parallel slices and pencil deletions: retain m of the q+1 projective directions of a two-dimensional quotient of F_q^6, excluding the kernel, for prime q and 2≤m≤q.",
    "why": "The two constructions have identical flag counts when the pencil has t=q+1−m deleted hyperplanes. This is a cheap exhaustive test: at each q, at most four integer evaluations settle every slice count.",
    "compute": "Write [a choose b]_q for a Gaussian binomial, zero out of range. The number of allowed k-spaces is N_k=[6 choose k]_q−t[5 choose k]_q+(t−1)[4 choose k]_q for k>0. For flag ranks T={k_1<⋯<k_s}, multiply N_(k_1) by ∏_{i>1}[6−k_(i−1) choose k_i−k_(i−1)]_q; set F(∅)=1. Use the rank-r flag rule: β(A)=Σ_{T⊆A}(−1)^(|A|−|T|)F(T), and g_j sums β([r−1] minus S) over nonconsecutive j-subsets S of [r−2]. Then H*=(1+x)^(r−1)G(x/(1+x)^2), G(z)=Σg_j z^j.",
    "progress_signal": "D=g_1²−4g_0g_2 is quadratic at most in t. Check t=1,q−1 and, only for a convex quadratic with interior vertex, the two adjacent integers. A negative minimum gives the matroid and its exact quadratic certificate."
  },
  {
    "idea": "Decide the entire one-parameter family of rank-seven truncations of the cycle matroids of K_{3,n}, n≥6.",
    "why": "Rank-three flats already distinguish four-cycles from forests. More importantly, all n can be tested using flag counts on graphs with at most nine vertices, rather than by choosing a search cutoff.",
    "compute": "A proper flat consists of disjoint complete bipartite blocks; a block with a left and b right vertices contributes rank a+b−1. Thus the largest proper flat in a flag uses at most six right vertices. For each nonempty rank set T⊆[6], count flags on K_{3,b} whose largest flat uses all b right vertices, obtaining C(T,b). Then F_n(T)=Σ_{b≤6} binom(n,b)C(T,b). Apply the flag rule to obtain the cubic G_n exactly; its coefficients have degree at most six in n.",
    "progress_signal": "Isolate the negative intervals of disc(G_n), of degree at most 24 in n. An integer n≥6 in one gives a certificate; if none exists, the whole family is excluded. The four-cycle's local characteristic discriminant is not the test."
  },
  {
    "idea": "Use one first-flat count for projective geometries with one flat deleted and for geometries with two complementary flats deleted.",
    "why": "Deletion changes the choice of the smallest space in a flag, but every extension of an allowed space remains available. This gives asymmetric matroids with only 32 or 64 rank sets to count at ranks six and seven.",
    "compute": "For a deleted codimension-c space in F_q^n, use N_k=[n choose k]_q−[n−c choose k]_q and truncate to rank r=6 or 7. For complementary deleted spaces of dimensions u,v, use n=u+v and N_k=[n choose k]_q−[u choose k]_q−[v choose k]_q for k>0 and q≥3; start with u=v=3. In both cases count flags by multiplying N_(k_1) by the Gaussian extension factors in ambient dimension n, then apply the rank-r flag rule.",
    "progress_signal": "For one deletion at fixed q,c, the quadratic or cubic discriminant has degree at most 10 or 24, respectively, in Y=q^n. Intersect its exact negative intervals with admissible powers q^n. For (u,v)=(3,3), isolate directly in q and check for a prime power."
  },
  {
    "idea": "Test doubled Vámos rank data on four blocks of sizes (m,m,n,n), m,n≥4, including the proposed ray (m,n)=(t,t²).",
    "why": "Five block pairs have rank six while the last pair spans rank eight. The two block sizes independently reweight these different intervals. This is a more asymmetric candidate than the homogeneous geometries, yet 49 exact evaluations recover its entire gamma polynomial.",
    "compute": "Set c(∅)=0, singleton capacities to 4, pair capacities to 6 except c({3,4})=8, and larger capacities to 8. For counts v use r(v)=min_S(c(S)+Σ_{i∉S}v_i). Enumerate flat types with coordinates 0,1,2,3 or full, retaining v when every nonfull increment raises rank. Count flags using Z_uv=∏binom(v_i,u_i) for nested types and apply the rank-eight flag rule. Before a flag fills a block it selects at most three individual points there, so each gamma coefficient has bidegree at most (6,6). Interpolate on {4,…,10}².",
    "progress_signal": "First isolate the negative intervals of the cubic discriminant D(t,t²) for integers t≥4; then test independent sizes by isolating D(m,n) in m at fixed n. Report the sizes, cubic, and negative integer discriminant."
  },
  {
    "idea": "Combine the common-point constructions in one flag computation, prioritizing three projective planes of independent orders 2^a, 2^b, 2^c with their shared point deleted.",
    "why": "Deleting the shared point removes just its singleton flat from the flag poset: every larger flat containing it still spans it along a retained line. In rank seven this changes the lower gamma coefficients but not the cubic coefficient. The same computation covers rank-seven truncations of m equal-order planes and rank-six truncations of two glued projective 3-spaces.",
    "compute": "Glue the branches along one point p, with disjoint coordinates modulo p. A flat type (e,a) records whether it contains p and its projected dimension a_i in each branch of quotient dimension b_i and field order q_i. Its rank is e+Σa_i. The extension count to a componentwise larger type (f,k) is ∏[b_i−a_i choose k_i−a_i]_(q_i) q_i^((1−f)(k_i−a_i)). Sum products along the selected proper ranks; omit (1,0) for point deletion. For many identical branches, group them by projected dimension. Apply the flag rule.",
    "progress_signal": "Test the cubic discriminant on unequal field-size rays for the three planes, and the quadratic discriminant for the two 3-spaces. On a ray q_i=Q^(w_i), exact univariate sign isolation can test arbitrarily large admissible powers of two."
  },
  {
    "idea": "Sweep intact cyclic Dowling geometries Q_r(C_m), treating the complete-graph matroids as the same computation at m=1.",
    "why": "One state per corank suffices. For m=1 the matroid is M(K_{r+1}); K_8 is already a positive check, since its gamma cubic has alternating signs at −5, −1, −1/10, 0. Start the graph sweep at K_9 rather than repeating it.",
    "compute": "Represent Q_r(C_m) by the coordinate vectors and e_i−ζ^a e_j for all m phases. Set b_ik=[t^k]∏_{j=0}^{i−1}(t+1+jm), T_0=1, and T_i=Σ_{k<i} b_ik w_(i−k) T_k. Then H*=Σ_{k=0}^r b_rk T_k. At rank seven extract the gamma cubic and isolate its discriminant as a polynomial of degree at most 24 in m.",
    "progress_signal": "A negative discriminant at an integer m≥3 certifies failure. At higher ranks, including K_9 onward, report the exact gamma polynomial and the Sturm variations at −∞ and 0 of its square-free part; a root count below its degree certifies failure."
  },
  {
    "idea": "Test rank-six lifts of conic arcs: in F_q^6 retain the projective points of a three-dimensional kernel and all points over t quotient directions [1:s:s²], 0≤s<t, for prime q≥5 and 4≤t≤q.",
    "why": "The kernel geometry stays fixed while the quotient is U(3,t). Only 16 flat types are needed, and the discriminant has degree at most four in the arc size.",
    "compute": "A flat type (a,i) records kernel-intersection and projection dimensions. The number of type-(a,i) flats under a fixed type-(b,j) flat is [b choose a]_q q^((b−a)i) n_ij for componentwise inclusion. Here n_ij=binom(j,i), except n_i3=binom(t,i) for i<3. Multiply these counts down flags from the top (3,3) and apply the rank-six flag rule. Only one step can leave projection dimension three, so each g_i is at most quadratic in t.",
    "progress_signal": "At fixed q, isolate the negative intervals of g_1²−4g_0g_2 in t and intersect with the integers from 4 to q. A hit supplies an explicit arc and an exact discriminant."
  },
  {
    "idea": "Test rank-seven truncations of PG(3,q) ⊕ PG(3,s) for independent prime powers q,s.",
    "why": "This retains two independently tunable field sizes while truncation replaces the final rank-eight interval. Its 23 flat types make an exact two-parameter calculation inexpensive.",
    "compute": "Use proper types (a,b) with 0≤a,b≤4 and a+b≤6, plus top (4,4) of rank seven. The number of type-(a,b) flats under type-(c,d) is [c choose a]_q[d choose b]_s, including when the upper type is top. Multiply these counts down flags of each rank set T⊆[6] and apply the flag rule to get the cubic G over Z[q,s].",
    "progress_signal": "For fixed q, isolate the negative intervals of disc(G) in s. An admissible prime power in one certifies failure; absence of one settles that q for all s, not just for a finite grid."
  },
  {
    "idea": "Test rank-seven truncations of cyclic Dowling geometries after deleting p coordinate vectors, with ambient rank n≥7, group order m≥3, and 0≤p≤n; skip the intact n=7 case already covered above.",
    "why": "Coordinate deletion breaks the intact family's symmetry but keeps every flag count affine in p: nested zero blocks cannot encounter two different forbidden singleton zero blocks.",
    "compute": "For selected ranks 0=s_0<s_1<⋯<s_k≤6, at step j set N=n−s_(j−1), L=n−s_j, h=N−L. With S denoting Stirling numbers of the second kind, put W_j=Σ_{z=0}^h binom(N,z)S(N−z,L)m^(h−z), B_j=S(N−1,L−1)m^h, and I_j=S(N−1,L)m^(h−1). The flag count is ∏W_j−p Σ_i(∏_{j<i}B_j)I_i(∏_{j>i}W_j), subtracting flags at their first forbidden singleton. Apply the rank-seven flag rule.",
    "progress_signal": "At each n,m, isolate the negative intervals of the gamma cubic's discriminant, of degree at most four in p. Report an integer p in [0,n], the resulting cubic, and its negative discriminant; otherwise all deletions at that n,m are excluded."
  }
]
