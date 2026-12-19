[
  {
    "idea": "Search even chains of bags, merging widened ends, subdivided singleton bridges, clique bags, and sparse layered arms.",
    "why": "The excluded path P_(2r), r≥2, starts with R−rad=√2−3/2<0. A cyclic modification need not lower R; it only has to increase R by less than 3/2−√2. Short clusters of widened bags are cheap to test first.",
    "compute": "Use 2r bags of widths a_i and internal regular degrees k_i, with 0≤k_i<a_i and a_i k_i even. At interface i put g_i=gcd(a_i,a_(i+1)); join labels whose difference modulo g_i is less than q_i, where 1≤q_i≤g_i. This gives m_i=q_i a_i a_(i+1)/g_i edges. With missing boundary counts zero, d_i=k_i+(m_(i−1)+m_i)/a_i and R=Σ_i m_i/√(d_i d_(i+1))+Σ_i a_i k_i/(2d_i). For complete interfaces require an enlarged interior bag. For sparse interfaces require singleton ends, a singleton middle bag, and an enlarged interior bag. Both cases contain a cycle and have rad=r: the ends force the lower bound, and a middle bag supplies a center.",
    "progress_signal": "An explicit width, degree, and interface vector with R<r is decisive. Relative to the singleton path, edges between degree-2 singletons contribute zero change, so long unchanged runs need not be enumerated."
  },
  {
    "idea": "Optimize all coordinate stretches of an antipodal hypercube overlay in one exact calculation.",
    "why": "The starting cycle attains equality. Unlike a generic subdivision search, this one preserves an exact radius formula and eliminates every unbounded length parameter before enumeration.",
    "compute": "Choose d≥2, a permutation π, and t≤ord(π). Unite the monotone cube paths with flip orders π^j(1),…,π^j(d), 0≤j<t, and their complements. Deduplicate edges; let E_i be the direction-i edges, x_v=1/√deg(v), and R₀=Σ_uv x_u x_v. Stretch direction i uniformly to length L_i, using complementary bit expansions. Then rad=Σ_i L_i: every vertex has an antipode at that Hamming distance, and the zero vertex reaches every vertex within it. The first stretch changes R−rad by A_i=Σ_(uv∈E_i)[(x_u+x_v)/√2−x_u x_v]−1. Every subsequent unit costs |E_i|/2−1≥0.",
    "progress_signal": "Test R₀−d+Σ_i min(0,A_i)<0. If it holds, the certificate uses L_i=2 exactly for negative A_i and 1 otherwise. A negative A_i alone is not a counterexample."
  },
  {
    "idea": "Search periodic partial blow-ups of an even cycle, without taking a prism.",
    "why": "Opposite bags fix the radius even when interfaces are incomplete. One period decides every repetition count, so short asymmetric patterns get priority.",
    "compute": "Repeat p≥3 bags 2q times. Bag i has type counts n_i=(1,s_i−1) for its hub and satellites. Across interface i use M_i=[[1,1],[1,b_i]], b_i∈{0,1}. With cyclic indices, set d_i=M_(i−1)^T n_(i−1)+M_i n_(i+1) and w_i(t)=n_i(t)/√d_i(t). Then S=Σ_i w_i^T M_i w_(i+1), R=2qS, and rad=qp: opposite bags give the lower bound and a hub attains it.",
    "progress_signal": "An exact comparison S<p/2 certifies the explicit graph at q=1. Equality gives no reason to try more repetitions."
  },
  {
    "idea": "Use a spanning-tree leaf certificate to prune candidates before computing radius; it eliminates both proposed searches over subdivisions of ordinary cores.",
    "why": "Put Q=Σ_uv(1/√d_u−1/√d_v)²=n−2R. If a spanning tree has ℓ leaves, its diameter is at most n−ℓ+1, so 2rad≤n−ℓ+2. Thus Q≤ℓ−2 certifies R≥rad. Even ℓ=Δ is available as a lower bound on the achievable leaf count by extending a maximum-degree star.",
    "compute": "For subdivided K_q, q≥4, let s count subdivided edges. Lift a core spanning star whose center meets at most 2s/q of them, and hang each remaining subdivided edge's interior from one end. This gives ℓ≥max(q−1,s(1−2/q)). Exactly Q=s(1−√(2/(q−1)))²≤s(1−2/q)(1−2/(q−1))≤ℓ−2. For the rim with two k-spoke hubs, lift the two stars joined by one rim edge, giving ℓ≥2k−2. Put u=1/√2, v=1/√3, w=1/√k. Each rim segment contributes at most 2(u−v)² and each spoke at most (u−v)²+(u−w)², regardless of length. Hence Q≤2k[3(u−v)²+(u−w)²]<2k−4 for k≥10.",
    "progress_signal": "Both subdivision families satisfy the inequality for every length vector, including the examples where adding hubs lowers R. Elsewhere, Q>ℓ−2 only means the filter is inconclusive."
  },
  {
    "idea": "Search many overlapping Gray-cycle chords inside one arc, measuring degree variation against the exact shortcut saving.",
    "why": "Confining chords to one arc makes the radius cheap to certify. Prioritize many hubs rather than one- or two-fan caps: for a return cycle with at most two chord hubs and maximum degree M≥3, hub-incident edges contribute at most 2(M−2)/3 to Q, and other rim edges at most 4(M−2)(1/√2−1/2)². Their sum is below M−2, so the leaf certificate rules these caps out.",
    "compute": "On the reflected Gray cycle of N=2^d vertices choose b≤N/3 and even-index hubs H⊆[0,b]. Add their noncycle cube edges staying inside the arc. Compute the terminal distance s on the chord endpoints and arc terminals, weighting intervening rim segments by their lengths. The untouched arc and a shortest terminal path form an even isometric cycle of length N−b+s. Clipping each cap vertex's distance from terminal 0 at s retracts the cap onto that path without increasing distances; terminal 0 attains eccentricity (N−b+s)/2. Compute Q only on chords and rim edges incident to chord endpoints.",
    "progress_signal": "Q>b−s is exactly R<rad. Report d, b, H, the integer s, and the strict radical comparison; a drop in R from the unmodified cycle is insufficient."
  },
  {
    "idea": "Test periodically overlapping clique intervals on an even rim.",
    "why": "Overlapping intervals can change many degrees without buying independent shortcuts. Both the index and the exact ball-growth test compress to one period.",
    "compute": "Take n=2kp, k≥2, p≥4. Make [jp,jp+a] and [jp+s,jp+s+b] cliques modulo n for 1≤a,b,s<p. On the integer lift write the closed neighborhood of i as [L(i),U(i)] and d_i=U(i)−L(i). Then R=2kΣ_(i=0 to p−1)Σ_(j=i+1 to U(i))1/√(d_i d_j). The endpoint maps are nondecreasing, so the radius-r ball projects from [L^r(i),U^r(i)]. Compute map powers by repeated squaring on residues modulo p, retaining the integer displacements.",
    "progress_signal": "Set r=floor(R) exactly. A counterexample is certified precisely when U^r(i)−L^r(i)<n−1 for every residue i; testing only one prospective center is insufficient."
  },
  {
    "idea": "Use one root-edge midpoint calculation for both line-graph proposals.",
    "why": "Unequal triangle-route bundles and a cycle with three bunches of pendant paths share the same exact evaluator. Rank them later: both route lengths and multiplicities vary, and the radius test must distinguish positions on the same route from positions on a different copy.",
    "compute": "Use either root H: three hubs with one length-a_i route and k_i additional length-b_i routes per side, or a cycle with three marked gaps and a length-t_i arm plus b_i two-edge arms at each mark. For each root edge e=uv set z_e=1/√(deg_H(u)+deg_H(v)−2). Then R(L(H))=Σ_v[(Σ_(e∋v)z_e)²−Σ_(e∋v)z_e²]/2. For radius, represent line vertices by root-edge midpoints. Between two midpoints minimize the distances through their route endpoints using weighted shortest paths between joints; also allow the direct segment on the same physical route. For a fixed center and trial radius, these tests cover prefixes, suffixes, and possibly a central interval of target midpoints. Identical routes use multiplicities for R and need only same-copy versus other-copy tests for radius.",
    "progress_signal": "At r=floor(R), certify that every possible center misses a target midpoint, or give the exact minimum eccentricity directly. No strict counterexample is established by the proposals themselves."
  }
]
