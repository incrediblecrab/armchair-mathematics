[
  {
    "idea": "Test rectangular cuts between two cliques, then repeat the rectangle. Take K_p and K_q, p≤q, and join r disjoint pairs of marked sets by K_{a,b}, with ra≤p and rb≤q. Skip regular graphs and the logged equal-clique bridge and full star.",
    "why": "The r=1 case directly tests the gap in the log. Increasing r tests whether distributing the same kind of cut changes the outcome. Both searches cost one quartic per tuple.",
    "compute": "Write A=ra, B=rb, h=p−1, j=q−1, u=h+b, v=j+a and Δ(x,y)=(1/√x−1/√y)². Then 2R=p+q−A(p−A)Δ(h,u)−B(q−B)Δ(j,v)−rabΔ(u,v). For adjacency shifted by I, the cell polynomial is P(x)=x²(x−p)(x−q)−ab(x−p+A)(x−q+B). The only additional positive eigenvalue is √(ab), with multiplicity r−1.",
    "progress_signal": "For p=q=k, try a fixed and b proportional to k. The cheap sufficient certificate is k−R>rab/k, by compression to the two clique indicators. Otherwise count roots of P strictly above R and add r−1 if ab>R²; a total of at least two certifies a counterexample."
  },
  {
    "idea": "Vary shared neighbors while holding λ₂ fixed. Take two k-cliques and two t-vertex hub groups. Each group sees U in its own clique and V in the opposite clique, with a=|U|>b=|V|≥1. Make all 2t hubs either independent or a single clique.",
    "why": "This merges both shared-hub proposals. Adding labels to U∩V while keeping the exclusive sets fixed changes R without changing λ₂, so an entire slice can be searched against one spectral threshold.",
    "compute": "Let n_i count labels belonging to exactly i of U,V, d_i=k−1+it, and H=a+b for independent hubs or a+b+2t−1 for clique hubs. With Δ(x,y)=(1/√x−1/√y)², R=k+t−Σ_{i<j}n_i n_jΔ(d_i,d_j)−tΣ_i i n_iΔ(d_i,H). Put γ=1 for independent hubs and 0 otherwise. The odd block gives λ₂+1 as the unique root x>k of (x−k)[x(x−γ)−tn₁]=t(a−b)².",
    "progress_signal": "Minimize R over the feasible shared-set sizes first. The minimizing tuple refutes the conjecture exactly if R≤k or (R−k)[R(R−γ)−tn₁]<t(a−b)² for R>k."
  },
  {
    "idea": "Search cospectral star/triangle cuts. In K_k on the left choose four disjoint t-sets X₀,…,X₃; on the right choose three disjoint a-sets Y₁,Y₂,Y₃, with k>max(4t,3a). Join Y_i to X₀∪X_i, or instead to the other two X-blocks.",
    "why": "Godsil–McKay switching preserves λ₂ and the cut size but changes the degree concentration. Only the smaller of the two R values needs testing, and neither cut is a single rectangle.",
    "compute": "Compute D=k−R for each mate from D=½Σ_edges(1/√d_u−1/√d_v)². The left cross-degrees on the four blocks are (3a,a,a,a) or (0,2a,2a,2a); each marked right vertex has cross-degree 2t. Set c=6at/k and F(s)=s²(k−s)²−4at(3t−s)(3a−s). The common deficit k−1−λ₂ is the unique zero of F on [0,c], where F is increasing.",
    "progress_signal": "Let D* be the larger deficit. D*>c, or D*≤c and F(D*)>0, is an exact certificate for the mate attaining D*. Prioritize growing a or t; fixed a,t approach equality from above."
  },
  {
    "idea": "Unify length-three path bundles, regular port cuts and mirror P₆ blow-ups. In each of two K_k cores, attach h ports to the same a marked vertices, 1≤a<k. Use independent ports with a matching cut, or clique ports with an r-regular cut, 1≤r≤h≤k. Include the complete port cut r=h for arbitrary h.",
    "why": "The P₆ proposal is exactly the complete-cut clique-port case. The merged search varies internal attachment and cross degree separately, with one cubic sign test for all three constructions.",
    "compute": "Let ℓ be the internal port degree, r=1 for independent ports, u=k−a, and (d₀,d₁,d₂)=(k−1,k−1+h,a+ℓ+r). Then R=k+h−ua(1/√d₀−1/√d₁)²−ah(1/√d₁−1/√d₂)². The odd block of adjacency shifted by I gives λ₂+1 as the unique root above k of P(x)=x(x−k)(x−1−ℓ+r)−ah(x−u). A concrete regular cut joins port i to j when (i+j) mod h<r.",
    "progress_signal": "R≤k or, for R>k, P(R)<0 certifies a violation. Start with the near-equality P₆ slice h fixed, a growing, a/k small; then decrease r to test the effect of removing cross edges."
  },
  {
    "idea": "Use line graphs of partially leaf-decorated K_{2,r}. Attach p≥1 private leaves to each of the two hubs and t≥1 leaves to each of s common neighbors, 2≤s≤r. The fully decorated proposal is s=r.",
    "why": "The spectrum relevant to the test is independent of s, while R is a convex quadratic in s. This gives an exact optimization rather than a four-parameter sweep.",
    "compute": "Set k=p+r, (a,b,c,d)=(k−1,k,k+t,t+1), and Δ(x,y)=(1/√x−1/√y)². Then R=k+st/2−p(r−s)Δ(a,b)−psΔ(a,c)−s(r−s)Δ(b,c)−stΔ(c,d). Exactly λ₂=max{(k−3+√((k+1)²−4r))/2, (t−1+√((t−1)²+8t))/2}.",
    "progress_signal": "For each p,r,t, test the integer in [2,r] nearest the quadratic minimizer. R<1+λ₂ there is a radical certificate; a nonnegative margin there rules out every s for that triple."
  },
  {
    "idea": "Switch a pair of cliques near two disconnected dense cores. Take cliques L,R of size t and A,B of size 2a, each of A,B split into equal halves. Split R into R₀,R₁,R₂ of sizes t−b−c,b,c. Join L to A, R₀ to B, R₁ to A₁∪B₁ and R₂ to A₁∪B₂. For the mate, complement every outside neighborhood in A∪B.",
    "why": "With a,b,c≥1 and t≥max(3,b+c), the switch preserves the spectrum but can create a leaf and lower R. Unlike the star/triangle switch, it redistributes edges without adding any to the edge count of two disjoint K_{t+2a}.",
    "compute": "For each mate count R by cell pairs: a clique cell of size m and degree d contributes m(m−1)/(2d), and a join of cells i,j contributes m_i m_j/√(d_i d_j). Build the quotient Q of just the first mate on its at most eight nonempty cells, with diagonal m_i−1 and entry m_j on a join. All omitted adjacency eigenvalues are −1.",
    "progress_signal": "Use R*=min(R₊,R₋). If R*<t, the induced L∪R already certifies a violation by interlacing. Otherwise require at least two positive eigenvalues of diag(m_i)[Q−(R*−1)I] by exact inertia; a decrease in R under switching alone is not enough."
  },
  {
    "idea": "Test the four-exception cube expansion. Replace cube vertices 000,100,011,111 by cliques of sizes k−a−2,a,b,k−b−2, respectively, with 1≤a<b≤k−3. Keep the other vertices single and join fibers completely along cube edges.",
    "why": "Two disjoint induced K_{k−2} keep λ₂≥k−3, while the extreme imbalance a=1, b=k−3 gives a limiting Randić deficit greater than one. This is a reason to test that boundary, not a certificate that it crosses.",
    "compute": "Put d=k−1, p=d+b−a, q=d−b+a and Δ(x,y)=(1/√x−1/√y)². Then D=k−R=(p−1)Δ(p,d)+(q−1)Δ(q,d)+Δ(p,q). For fiber sizes s_i use the symmetric quotient B with diagonal s_i−1 and entries √(s_i s_j) on cube edges. All other adjacency eigenvalues are −1.",
    "progress_signal": "D>2 would certify a violation immediately. For D≤2, require two strictly positive eigenvalues of B−(k−D−1)I by exact inertia, starting at the extreme imbalance and moving inward."
  },
  {
    "idea": "Test two clique cores with independent fringes. On each side form a clique of a hubs and b ordinary vertices, attach p independent vertices only to its hubs, and join the two hub sets completely; take a,p≥1 and b≥2.",
    "why": "This is a cheap test of whether increasing fringe size can overturn a near-equality regime without changing the cut. For fixed a,p the margin instead approaches zero from above as b grows.",
    "compute": "Let h=2a+b+p−1 and d=a+b−1. Then R=a+b+p−ab(1/√d−1/√h)²−ap(1/√a−1/√h)². The shifted odd quotient gives λ₂+1 as the unique root x>b of the increasing function f(x)=x−ab/(x−b)−ap/(x−1).",
    "progress_signal": "Vary a or p with b. R≤b is already a certificate; otherwise certify f(R)<0 by exact radical arithmetic."
  },
  {
    "idea": "Search irregular clique blow-ups of C₆. Use six positive fiber sizes s_i in cyclic order, with some s_i≠s_{i+3}. Start with (k,a,a,k,b,b), then relax the paired sizes.",
    "why": "In the starting slice, reallocating a+b between the two paths preserves an explicit odd eigenvalue. Even the unrestricted six-parameter search needs only a quartic.",
    "compute": "Put d_i=s_{i−1}+s_i+s_{i+1}−1 and R=Σ_i[s_i(s_i−1)/(2d_i)+s_i s_{i+1}/√(d_i d_{i+1})]. The nonzero shifted adjacency eigenvalues are the roots of det(xI−(I+A(C₆))diag(s_i))/x². In the starting slice, (k+√(k²+4k(a+b)))/2 is a non-Perron shifted eigenvalue.",
    "progress_signal": "R below that explicit eigenvalue certifies a violation without isolation. Otherwise require at least two quartic roots strictly above R, counted with multiplicity. Fixed unequal a,b and growing k alone give a positive asymptotic margin."
  },
  {
    "idea": "Join two split graphs through their independent cells. Use four consecutive cells of types clique, independent, independent, clique, of sizes p,a,b,q; join consecutive cells completely. Take p,q≥2 and max(a,b)≥2 with a,b≥1.",
    "why": "The two side spectral radii can be balanced even when their clique sizes differ. This tests asymmetry outside the two-clique cut construction with only two radical comparisons.",
    "compute": "Set (u,v,w,z)=(p+a−1,p+b,q+a,q+b−1). Then R=p(p−1)/(2u)+pa/√(uv)+ab/√(vw)+bq/√(wz)+q(q−1)/(2z). Write f(p,a;x)=x(x−p+1)−pa and let L be the larger of the positive roots of f(p,a;x) and f(q,b;x). The quotient polynomial is P(x)=f(p,a;x)f(q,b;x)−ab(x−p+1)(x−q+1); λ₂ is its unique root in (0,L).",
    "progress_signal": "Prioritize a≠b with the two side roots close. The exact hit condition is R−1<L and P(R−1)>0."
  },
  {
    "idea": "Use unequal clique blow-ups of a crown graph. Index each shore by 0,±1,…,±h, h≥2, joining L_i to R_j for i≠j. Give L₀,R₀ size k; for i>0 give L_i,R_{−i} size a and L_{−i},R_i size b, with k≥1 and a>b≥1.",
    "why": "At fixed a+b the leading odd eigenvalue does not move when a−b changes. The useful regime is growing a+b: fixed h,a,b and growing k already approach equality from above.",
    "compute": "Set s=a+b, T=k+hs, δ=a−b and let u,v,w be the reciprocal square roots of T−1,T−1+δ,T−1−δ. Then R=T−kha(u−v)²−khb(u−w)²−h(h−1)ab(v−w)². For the shifted spectrum set D=diag(k,a,b) and C=[[0,ha,hb],[k,ha,(h−1)b],[k,(h−1)a,hb]]. Exactly λ₂+1 is the maximum of s, the middle eigenvalue of D+C, and the larger root of x²+((h−1)s−k)x−(2h−1)ks.",
    "progress_signal": "Minimize R over the allowed imbalances at fixed h,k,s to test the fixed odd root first. If that test misses, compare the middle cubic root with R for each imbalance before excluding the slice."
  },
  {
    "idea": "Partially subdivide a rectangular cross cut between two K_k. Subdivide either all edges of a marked subrectangle, or s disjoint edges of a square a×a cut, once each with distinct new vertices. Test a single subdivided edge only once across the two descriptions.",
    "why": "At fixed subdivision count, the rectangle shape can change λ₂ without changing R. Rank this later because every subdivision increases R; weakening the coupling must first pay that exact cost.",
    "compute": "For an a×b cut put h=k−1+b, j=k−1+a. If m cut edges are subdivided, add m[1/√(2h)+1/√(2j)−1/√(hj)] to the unsubdivided R. Set T=R−1, let A₀ be adjacency on the original vertices after removing those m edges, and let Z have one endpoint-indicator column per removed edge. By Schur complement the number of adjacency eigenvalues above T equals the positive inertia of T(A₀−TI)+ZZᵀ. For a rectangle this reduces to at most six cell indicators plus scalar within-cell contrasts.",
    "progress_signal": "At fixed m compare feasible rectangle factorizations. A positive inertia of at least two is an exact certificate. For the symmetric matching with b=a and k−a≥2, the cheaper equivalent test is T−(k−a−1)−(k−a)[s/T+(a−s)/(T+1)]<0."
  }
]
