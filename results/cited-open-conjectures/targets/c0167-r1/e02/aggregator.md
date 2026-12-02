[
  {
    "idea": "Test two partially attached bridge endpoints first. Take two disjoint K_k, add the edge hj, and join h to s vertices of the first clique and j to t vertices of the second, where k≥3, 1≤s≤t≤k and s<k. This merges all three P₆ proposals.",
    "why": "The evidence favors the conjecture, but this family retains the single bridge, escapes the minimum-degree cutoff, and costs only two scalar sign tests per parameter triple. At s=t=k−1, compression to the two half-indicators gives G≤3/(k+1), without assuming its sign.",
    "compute": "Put a=1/√k, b=1/√(k−1), c_u=1/√(u+1), and D_u=u(k−u)(a−b)²+u(a−c_u)². Then R=k+1−[D_s+D_t+(c_s−c_t)²]/2. For x>k put e_u(x)=1−x+u/x+u²/[x(x−k)]. Eliminating the cliques from A+I−xI gives the matrix with diagonal e_s(x),e_t(x) and off-diagonal 1.",
    "progress_signal": "A triple is a counterexample exactly if R≤k, or if e_s(R)>0 and e_s(R)e_t(R)>1 for R>k. The first branch is strict because the Schur matrix is positive definite just above k. Start with one missing attachment, (s,t)=(k−1,k), then vary the two deficits independently."
  },
  {
    "idea": "Compare both members of a Godsil–McKay switching pair. Use four a-cliques X₁,…,X₄, joined only in pairs 12 and 34, and two anticomplete b-cliques L,B. Split L in sizes b−r−s,r,s; their respective X-neighborhoods are 12,13,14, while B sees 34. Switch by complementing every outside vertex's X-neighborhood. Take a,r,s≥1 and b≥max(2,r+s).",
    "why": "Switching changes R at exactly fixed λ₂. Fixed a,r,s retain an O(1/(b+2a)) upper bound on the gap, while r+s=b produces a degree as low as 2a−1. The four-vertex switch is already the case a=1.",
    "compute": "For each member use its nonempty clique cells of sizes N_i and degrees d_i=N_i−1+Σ_{j joined to i}N_j. Then R=Σ_i binom(N_i,2)/d_i+Σ_{joined i<j}N_iN_j/√(d_i d_j). Form only the seed quotient Q, with diagonal N_i−1 and entries N_j on joins. Its omitted eigenvalues are −1, and interlacing on L∪B gives λ₂≥b−1.",
    "progress_signal": "Start with a=1 and r+s=b, comparing balanced and skew splits. For a disproof, identify the member attaining the smaller R and give a rational q>R−1 such that diag(N_i)(Q−qI) has at least two positive eigenvalues. The certificate has order at most eight; a decrease in R alone is not a violation."
  },
  {
    "idea": "Vary shared neighborhoods of matched gateways at fixed λ₂. Partition each of two K_k cores into H,T,U of positive sizes h,t,u. Give each side an r-clique of gateways, r≥1, joined to its own H and both T sets; match the gateway cliques perfectly.",
    "why": "At fixed k,h,r, moving vertices from U to T changes R but not λ₂. Selective attachments matter: j independent universal hubs on two cores of common radius p cannot work. With N core vertices in total, λ₂=p, m≥p(p+1)+jN and λ₁≤(p+√(p²+4jN))/2≤p+jN/(p+1), so R≥m/λ₁≥p+1. This also prunes the equal-radius cone proposal.",
    "compute": "Set c=(h,t,u), d=(k+r−1,k+2r−1,k−1), w_i=1/√d_i, and D=r+h+2t. Then R=(Σc_iw_i)²−Σc_iw_i²+2r(hw₁+2tw₂)/√D+r²/D. The odd block gives λ₂+1 as the unique root x>k of P(x)=(x−k)[x(x−r+1)−rh]−rh². Test R≤k, or P(R)<0 when R>k.",
    "progress_signal": "Minimize R over 1≤t<k−h before changing k,h,r. The proposed midpoint subdivision at r=1 need not be searched separately: it raises R by √(2/D)−1/D>1/k. It raises the odd gateway diagonal from 0 to 1, increasing λ₂ by at most 1/k, since the squared normalized gateway coordinate throughout is at most h/[(k−1)²+h]≤1/k."
  },
  {
    "idea": "Finish a bounded search for subdivided cut edges. Between two K_k add a complete cut X×Y of sizes s,t. At one x∈X subdivide its edges to r vertices T⊂Y using distinct new vertices Z. Take 2≤s,t≤k−2 and 1≤r<t.",
    "why": "Only 4≤k≤24 need testing. Subdivision preserves the old endpoint degrees, making it possible to bound its spectral benefit against its exact Randić cost. This differs from a complete cut between marked independent shores of two identical split graphs: there the new edges pay for the full loss on incident edges because a+r≤a+b−1, giving R≥2R(layer)≥ρ(layer)+1≥λ₂+1.",
    "compute": "Put D=k−1+t, E=k−1+s and η=1/√(2D)+1/√(2E)−1/√(DE). Compute R₀ by edge classes before subdivision; then R=R₀+rη. For the finite search form the neighbor-count quotient Q on {x}, X−{x}, L−X, T, Y−T, U−Y, Z, where L,U are the cores. Test whether diag(cell sizes)(Q−(R−1)I) has two positive eigenvalues. Omitted contrast eigenvalues are −1 or roots of z²+z−1, below the λ₂≥1 certified by two induced disjoint edges.",
    "progress_signal": "For the cutoff, put q=R−1 and delete Z to get C. The complement bound gives λ₂(C)+1≤k−(st−r)/(2k). Eliminating Z at q adds a positive matrix of norm (r+1)/q, so a violation requires η<1/(2k)+(r+1)/(rq), using R₀≥k−st/(2k). For k≥25 the log's stronger R₀≥k−st/[3(k−1)] gives q≥3k/5, while kη>√k−1≥4. The necessary upper bound is only 23/(6k). Thus an exact inertia scan through k=24 would settle the whole family."
  },
  {
    "idea": "Test clique-augmented cubes with one bridge. In each half join t vertices of K_k to every vertex of Q_d, then bridge the two cube origins; d≥2, k≥3, 1≤t≤k. The sparse-face facet proposal is a subfamily with t=k.",
    "why": "At fixed d and k−t, each half misses only a fixed number of clique edges, so the gap has an O(1/k) upper bound. Varying t then changes the bridge endpoint's degree without making the spectral calculation depend on the full cube order.",
    "compute": "Put h=2^d, a=k−1, b=k−1+h, c=t+d, and F(i,j)=(1/√i−1/√j)². Then R=k+h−t(k−t)F(a,b)−t(h−1)F(b,c)−tF(b,c+1)−dF(c,c+1). For one half's adjacency B and origin projector P, rank-one interlacing gives λ₂=λmax(B−P). Use the integer quotient on chosen and unchosen clique vertices and cube weight layers 0,…,d, dropping empty cells. Layer i has i neighbors in layer i−1 and d−i in layer i+1; subtract 1 on the origin diagonal.",
    "progress_signal": "Start at d=2 and vary k−t before increasing d. A rational q>R−1 and a Sturm count of at least one quotient root above q give an exact certificate of order at most d+3."
  },
  {
    "idea": "Use one test for both paired-star line-graph proposals. Identify one leaf of two k-stars. On each side add the same graph F on the k−1 private leaves: repeated disjoint cliques K_{d+1} or repeated disjoint stars K_{1,s}, with the remaining leaves isolated. Take the line graph of the resulting H.",
    "why": "The two spoke cliques retain their bridge, while F controls both the added vertices and the concentration of degree changes. The two proposals coincide for groups consisting of a single edge. The test is cheap, but the reported single-edge branch approaches equality from above only at order k⁻¹ᐟ².",
    "compute": "For each root edge e=uv put w_e=1/√(d_H(u)+d_H(v)−2). Exactly R=½Σ_v[(Σ_{e incident to v}w_e)²−Σ_{e incident to v}w_e²]. Put Q_F=D(F)+A(F). The incidence-matrix identity and interlacing after deleting the shared leaf give λ₂+1 as the unique root y>ρ(Q_F) of f(y)=y−k+1−1ᵀ(yI−Q_F)⁻¹1. In the resolvent sum an isolate contributes 1/y, a clique contributes (d+1)/(y−2d), and a star contributes (s+1)/y+4s/[y(y−s−1)].",
    "progress_signal": "Test R≤ρ(Q_F), or f(R)<0 when R>ρ(Q_F). Either is a strict radical certificate. Prioritize group sizes above two, comparing clique and star groups rather than retesting their common single-edge case."
  }
]
