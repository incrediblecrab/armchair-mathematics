[
  {
    "idea": "Optimize four-edge repairs of a missing rectangle at fixed λ₂. In K_k on classes X,Y,Z of sizes r,s,z≥1, delete X×Y to form H. Take two copies of H; for each pair in a nonempty mask B⊆X×Y, add all four edges between its endpoint copies.",
    "why": "This merges the arbitrary-mask, two-row, matching, nested, and biclique proposals. It ranks first because an entire degree class can be optimized exactly against one cubic. None of the proposals certifies a violation; the current exact evidence favors the conjecture.",
    "compute": "The odd block of A+I is J−A_{X×Y}; its Perron root θ is the largest root of x³−kx²+rsx+rsz. The even block has second eigenvalue ≤√(rs)<z+max(r,s)≤θ, so θ=λ₂+1 for every mask. Put d_i=deg_H(i)+2deg_B(i), w_i=1/√d_i. Then R=2Σ_{ij∈E(H)}w_iw_j+4Σ_{ij∈B}w_iw_j. At fixed margins minimize the last sum by minimum-cost bipartite flow.",
    "progress_signal": "Start with r≤2, where column-type counts suffice. Discard a margin class if k−min R≤rs/k, since k−θ=rs(θ+z)/θ²>rs/k. Otherwise an explicit minimizing mask and rational min R<q<θ certify a violation."
  },
  {
    "idea": "Switch dense halves across a sparse cut. Let X be a clique split into four equal cells X₀,…,X₃. An outside clique has a full-neighborhood class and three batches seeing X₀∪X_i. Switch the three half-neighborhoods to their complements. Bridge two such halves, allowing different batch sizes and roots inside or outside X.",
    "why": "A single bridge retains the near-tight clique baseline. Roots outside X allow independent optimization at fixed spectrum; roots inside X test unequal endpoint degrees without separating the unbridged Perron roots. The independent-satellite variant uses the same switch: attach each satellite to X₀∪X_i and a fixed subset of the dense core outside X.",
    "compute": "For a half rooted at v compute its adjacency polynomial p and root-deleted polynomial h by cell quotients. The bridged polynomial is P=p_Lp_R−h_Lh_R. Sum internal edge weights with the final root degrees, then add the bridge weight. The reflection 2J/|X|−I fixes outside roots, so minimize each internal sum independently there; for inside roots recompute h and the bridge weight for each choice.",
    "progress_signal": "For identical rooted halves discard R≥1+ρ(H) before isolating roots. For survivors require two roots of P above q−1 for rational q>R, counting multiplicity. A secondary fixed-spectrum cut is a permutation matching of the two four-vertex X sets: simultaneous reflection preserves that matching, so test only the lower-R mate."
  },
  {
    "idea": "Cross a matching at unequal-degree ports. In H mark one or two disjoint edges F. Keep both copies of H and add u_Lv_R and v_Lu_R for every uv∈F.",
    "why": "Relative to matching each port to its own copy, crossing uv lowers R by exactly (1/√D_u−1/√D_v)² at the same final degrees D, and raises the odd block by a positive semidefinite matrix. Both changes favor a violation; the one-edge test needs at most five cells.",
    "compute": "First take H to be K_c joined to two anticomplete cliques K_a,K_b, marking one edge from K_c to K_a. Next try K_k with two nonadjacent gateways seeing prefixes of sizes 1≤s<t≤k, marking the first gateway's edge to vertex 1 and the second's to vertex 2. Compute R=2Σ_{uv∈E(H)}1/√(D_uD_v)+2Σ_{uv∈F}1/√(D_uD_v). The adjacency blocks are A_H±A_F.",
    "progress_signal": "For one edge, λ₂=ρ(H−F) exactly: the even block differs from the odd block by a matrix with only one positive eigenvalue. For two edges, R<1+ρ(H−F) suffices; otherwise count eigenvalues above R−1 in both blocks before discarding."
  },
  {
    "idea": "Tune two shared gateway types between anticomplete cliques of orders k₁,k₂ equal or differing by one. Type i has p_i independent twins seeing S_ia in core a; the cut between types is complete or empty, indicated by ε. Start with p₁=p₂=1 and nonproportional attachment counts.",
    "why": "This merges the opposite-bias connectors, asymmetric two-hub proposals, and coupled gateway sets. Unlike the excluded private endpoints, both types meet both cores. One 2×2 inertia test covers unequal cores as well as overlaps, without assuming λ₂+1 exceeds both core orders.",
    "compute": "Sum R by final degree classes: a core vertex v has degree k_a−1+Σ_i p_i 1[v∈S_ia], and a type-i gateway has degree εp_{3−i}+Σ_a|S_ia|. For rational q>R away from the core orders, start T with diagonal (1−q)/p_i and off-diagonal ε. Add to T_ij the sum over a of |S_ia∩S_ja|/q+|S_ia||S_ja|/[q(q−k_a)].",
    "progress_signal": "A certificate is #{a:k_a>q}+n₊(T)≥2, where n₊ counts positive eigenvalues. Search the singleton types first. For equal cores with reversed attachment counts (a,b) and (b,a), only the most balanced feasible overlap split at each total needs testing: it minimizes R without changing the spectrum."
  },
  {
    "idea": "Match high-degree hubs with low-degree neighbors. In each half join K_b to both K_c and an independent p-set, with no edges between the latter two sets. Match the two K_b cells across halves, for b,c≥2 and p≥1.",
    "why": "The matching actually decreases R relative to the disconnected halves. This is a cheap three-integer test of whether that decrease exceeds the spectral loss; no characteristic-polynomial enumeration is needed.",
    "compute": "Set D=b+c+p and E=b+c−1. Then R=b²/D+c(c−1)/E+2bc/√(DE)+2p√(b/D). Define f(x)=x−(b−2)−bc/(x−c+1)−bp/x. The odd quotient gives λ₂ as the unique root above c−1; deleting the hub cell bounds the second even quotient eigenvalue by c−1.",
    "progress_signal": "After the log's degree and spectral filters, test R≤c or, when R>c, f(R−1)<0. Either condition is an exact violation for the specified tuple; merely lowering R is not."
  },
  {
    "idea": "Search line graphs of bipartite graphs with three hubs. For each nonempty S⊆{1,2,3}, put c_S vertices adjacent exactly to those hubs. Require the base graph F connected, with at least six edges and all three hubs used.",
    "why": "Two nearly equal large hub degrees retain the two dominant cliques of L(F). A small third hub can turn matching edges into triangles or introduce asymmetric defects. Seven counts suffice, and the spectral calculation has order three regardless of multiplicities.",
    "compute": "For e=uv in F let w_e=1/√(d_u+d_v−2). Compute R=½Σ_v[(Σ_{e∋v}w_e)²−Σ_{e∋v}w_e²]. For rational t>R+1 distinct from 1,2,3, form K(t)=diag(d₁−t,d₂−t,d₃−t)+Σ_S c_S 1_S1_Sᵀ/(t−|S|).",
    "progress_signal": "The unsigned incidence identity and Schur elimination give the exact certificate n₊(K(t))+Σ_{|S|>t}c_S≥2. Enumerate small third-hub degree first and discard cases already settled by the log's filters."
  },
  {
    "idea": "Optimize a single cut vertex between nonisomorphic cospectral cores. Use the four-singleton switching clique and outside clique from the bridge proposal, with b full-neighborhood vertices and three partial batches of size t. Attach a new vertex to nonempty sets in H and its switched mate H′.",
    "why": "Deleting the connector leaves two copies of the same Perron root ρ in the spectrum, so interlacing pins λ₂=ρ for every attachment choice. There is also a cheap exact filter on the total attachment size L.",
    "compute": "Let δ₀ be the minimum unbridged degree. Skip L≤4δ₀: at a selected vertex v of old degree d, its old incident weight sum is at most √(d/δ₀). Multiplying this by 1−√(d/(d+1)) bounds its share of old edge-weight loss by the new edge weight 1/√(L(d+1)). Hence R cannot fall below R(H)+R(H′)≥1+ρ in this range. For survivors enumerate selected counts by twin class and sum final edge weights.",
    "progress_signal": "Isolate ρ once per (b,t) using the core quotient. An attachment count vector with L>4δ₀ and R<q<1+ρ for rational q certifies a violation without diagonalizing any attached graph."
  },
  {
    "idea": "Merge the shared- and private-leaf defects using one preserved line-graph mode. Start with two k-stars sharing s leaves. Add a star among shared leaves, or a double star across the two private-leaf sets by joining L₁ to R₁,…,R_a and R₁ to L₁,…,L_b.",
    "why": "Both modifications annihilate the same signless-Laplacian eigenvector: shared leaves have value zero, and opposite private leaves have values +1 and −1. This preserves a spectral lower bound even for asymmetric defects.",
    "compute": "Let z be the larger root of z²−(k+1)z+s. Giving the hubs values ±(z−1) completes the eigenvector, so λ₂(L(F))+1≥z−1. Compute R by summing w_e w_f over unordered incident base-edge pairs, with w_uv=1/√(d_u+d_v−2).",
    "progress_signal": "First test R<z−1 exactly. If it fails, do not discard on that basis: an overtaking mode also certifies a violation if D_F+A_F−(q+1)I has two positive eigenvalues for rational q>R."
  },
  {
    "idea": "Trade triple intersections at fixed spectrum. In each of two K_k cores designate b disjoint four-vertex batches. Let three independent gateway sets have sizes h₁,h₂,h₃≥1 and no inter-gateway edges. Each batch sees gateway subsets (∅,12,13,23) or (123,1,2,3); unbatched vertices see none.",
    "why": "Unlike a two-neighborhood switch, this changes triple intersections while preserving every pairwise intersection. A nominally exponential search reduces to one spectrum and b+1 exact edge sums for each size tuple.",
    "compute": "For the core-to-gateway incidence matrix B, both BᵀB and Bᵀ1 are invariant, so eliminating the clique blocks preserves the characteristic polynomial. Every gateway has degree 4b. For core vertex v with t_v gateway neighbors put w_v=1/√(k−1+t_v). A core and its attachment edges contribute C=½[(Σw_v)²−Σw_v²]+Σt_vw_v/√(4b).",
    "progress_signal": "Compute λ₂ once on the all-first-pattern graph. The exact minimum is 2 min C over the b+1 possible counts of second-pattern batches. Only a strictly negative minimum gap qualifies; a difference between the two patterns' indices does not."
  },
  {
    "idea": "Reduce hub flips of split-graph decorations to one extremal line graph. Two hubs share one degree-two neighbor and each has ℓ≥1 private leaves. Take two copies of H=K_a joined to an independent b-set, a,b≥2; assign one vertex of every corresponding pair to each hub.",
    "why": "Flipping assignments preserves every incident edge-weight multiset and thus R. The largest λ₂ occurs with each copy assigned wholly to one hub, since flips only introduce signs in the odd block. This leaves one new seed per tuple rather than exponentially many orientations.",
    "compute": "Put h=a+b and k=h+ℓ+1. In the unmixed orientation the odd signless-Laplacian Perron quotient is Q=[[k,ℓ,a,b],[1,1,0,0],[1,0,h+a−1,b],[1,0,a,a+1]]. The even block borders the odd block by the shared neighbor, so interlacing gives λ₂(L(F))+1=ρ(Q)−1. Compute R from unordered incident base-edge pairs using final line-graph degrees.",
    "progress_signal": "Test whether the largest root of det(xI−Q) exceeds R+1. A nonpositive result excludes every orientation for that tuple. Keep a,b≥2 to avoid retesting the clique and star decorations already excluded."
  }
]
