[
  {
    "idea": "Search partially joined path layers with selectively subdivided bridges.",
    "why": "No proposal supplies a violating parameter. This is the cheapest search starting from a strict deficit: an even path has R−rad=√2−3/2 for order at least four. Widening a layer introduces a cycle, while subdividing a bridge between high-degree vertices can recover some of the lost deficit.",
    "compute": "Use layers 0,…,k with sizes s_i and marked counts 1≤a_i≤s_i. Make the ends singletons, widen an interior layer, and join consecutive-layer pairs iff at least one endpoint is marked. With out-of-range counts zero, put d_i=s_{i−1}+s_{i+1}, e_i=a_{i−1}+a_{i+1}, A_i=a_i/√d_i, B_i=(s_i−a_i)/√e_i. Then R₀=Σ_i(A_i A_{i+1}+A_i B_{i+1}+B_i A_{i+1}). Subdivide each bridge in a nonempty set J between consecutive interior singletons, making the final span N odd. The ends are distance N apart and a middle marked vertex has eccentricity (N+1)/2.",
    "progress_signal": "The exact gap is R₀−(k+1)/2−Σ_{i∈J}(1/√2−1/√d_i)(1/√2−1/√d_{i+1}). Test its sign in O(k) terms. For a negative result, insert one vertex per selected bridge and one extra on the first bridge only if needed for parity."
  },
  {
    "idea": "Search chord fans on even cycles, starting with overlapping fans on one arc; then allow staggered fans and pendant leaves.",
    "why": "The bare cycle is an equality case. Fans sharing shortcuts can increase degree imbalance without producing independent distance savings. The one-arc case has an exact test independent of the return-arc length.",
    "compute": "Let Δ=½Σ_edges(1/√d_u−1/√d_v)²=n/2−R. First place all chords on a rim arc of length A. Compute its endpoint distance s using the chords but not the return arc. Choose return length L≥2A with L+A even. Then rad=⌊(L+s)/2⌋: the return arc and an s-geodesic form an isometric cycle, every off-cycle vertex has a return-arc vertex at least that far away, and a return endpoint attains the bound. Count Δ from chords and rim edges incident to chord endpoints. For general fan placements, let H be the chorded rim and S the set receiving one leaf each. Compute rad=min_x max_y(dist_H(x,y)+1_S(y)) over rim vertices, and compute R from final degree-pair counts.",
    "progress_signal": "On one arc, Δ>⌈(A−s)/2⌉ is already a certificate; fix L=2A+(A mod 2). In the leaf search, radius rises by one exactly when every center of H has a farthest vertex in S. Discard leaf additions that fail this test if H itself does not violate the bound: adding a leaf strictly increases R."
  },
  {
    "idea": "Test antipodal prefix-chain cube graphs, optimizing all coordinate stretches exactly.",
    "why": "Radius stays fixed by an antipodal distance certificate even after asymmetric edge thinning. For each core, the best stretches require two evaluations per stretchable direction, not a search over length vectors.",
    "compute": "Take prefix sets of chosen permutations of [d] and their complements. Retain one available downward parent edge per nonempty set, plus every available edge in selected directions; require a cycle. Start with two permutations and all directions retained. Stretch selected direction i to length L_i, leaving other lengths one. In the cube with each bit repeated L_i times, reverse the flip orders on complementary stretched edges. Every vertex then has a complement at distance at least D=ΣL_i, while monotone paths from zero give ecc(0)=D. For a core edge with endpoint degrees a,b, charge 1/√(ab) at length one and (L_i−2)/2+1/√(2a)+1/√(2b) otherwise.",
    "progress_signal": "In each selected direction minimize its total charge minus L_i over L_i∈{1,2}. Beyond two the slope is m_i/2−1≥0, since the direction contains a complementary pair of edges. A negative sum of the independent minima gives both the exact gap and the attaining lengths."
  },
  {
    "idea": "Test triangular ladders of unequal widths on one side of an even rim.",
    "why": "Like the cube search, this preserves radius exactly, but evaluating a width vector takes only linear work and needs no core-distance computation.",
    "compute": "Take rim vertices v₀,…,v_k and a return path of length L, choosing L=2 for even k and 3 for odd k. Put a_i satellites adjacent to both v_i,v_{i+1} and completely join consecutive satellite sets. Projection of each satellite to v_i does not increase distances, giving the antipodal lower bound; a rim vertex reaches every satellite through one of its two rim neighbors within (k+L)/2 steps. With a_{−1}=a_k=0, put q_i=1/√(2+a_{i−1}+a_i) and p_i=1/√(2+a_{i−1}+a_{i+1}).",
    "progress_signal": "Test (q₀+q_k)/√2−1−k/2 + Σ_{i=0}^{k−1}[q_i q_{i+1}+a_i p_i(q_i+q_{i+1})] + Σ_{i=0}^{k−2}a_i a_{i+1}p_i p_{i+1}<0. This is exactly R−rad; longer return paths of the same parity add no candidates."
  },
  {
    "idea": "Search unequal-arm 3-suns, merging clique blow-ups and independent page multiplicities.",
    "why": "Three equal arms force one more unit of radius than the half-diameter ceiling. Unequal arms and multiplicities can be tested without recomputing shortest paths.",
    "compute": "Use three mutually joined central cliques. Root i sees just the other two central cliques and starts an arm of length L_i. Allow clique bags along arms, or additional independent pages with the same central neighbors as root i but no arm. For sorted lengths A≥B≥C, rad=⌈(A+B+2)/2⌉+[A=C]. The two longest tips give the diameter bound; when all lengths tie, each central clique misses one root. For each bag x of size s_x and internal degree h_x (zero or s_x−1), put D_x=h_x+Σ_{y~x}s_y. Then R=Σ_x s_x h_x/(2D_x)+Σ_{xy}s_x s_y/√(D_x D_y), counting each template edge once.",
    "progress_signal": "Start with tied lengths and then two long arms and one short arm. Compare the bag sum exactly with the radius above; consecutive identical arm terms can be counted by multiplicity."
  },
  {
    "idea": "Use one weighted-segment search for nonuniform clique subdivisions and four-hub rings with bypasses and arms.",
    "why": "Both families reduce to a small core with integer segment lengths. For clique subdivisions, redistributing lengths can change radius while leaving R exactly unchanged.",
    "compute": "Use K_q, q≥4, with arbitrary positive edge lengths; alternatively use a four-hub ring with backbone lengths s_i, b_i parallel bypasses of length L_i≥max(2,s_i) on link i, and a_i pendant arms of length h_i at hub i. A segment of length t and endpoint degrees d,e contributes 1/√(de) if t=1, otherwise (t−2)/2+1/√(2d)+1/√(2e). For a candidate center at integer offset x on segment ab of length l, weighted core distances D give h_u=min(x+D_au,l−x+D_bu). Split ab at the center, assigning it distance zero. On every resulting segment uv of length t the farthest distance is ⌊(h_u+h_v+t)/2⌋.",
    "progress_signal": "At r=⌊R⌋ test h_u+h_v+t≤2r+1 on all segments simultaneously. Split at route switches to solve linear inequalities in integer x. Infeasibility on every candidate segment certifies R<rad. For K_q cache R=n/2−j(1/√2−1/√(q−1))², where j counts subdivided edges."
  },
  {
    "idea": "Test periodic block contractions of cycle powers using interval growth on the integer lift.",
    "why": "Short blocks retain chords after contraction without adding quotient vertices. This is a broader parameter search, but large repetition counts need no expanded graph.",
    "compute": "In the s-th power of a cycle, contract consecutive blocks with periodic sizes w=(s repeated a times, 1 repeated b times, u repeated c times), 1≤u≤s. Use k periods of length p=a+b+c with M=kp>max(10,2s). For i<j the forward adjacency test is 1+Σ_{i<t<j}w_t≤s. Let U(i),L(i) be the furthest forward and backward neighbors on the lift. Then d_i=U(i)−L(i) and R=kΣ_{i=0}^{p−1}Σ_{j=i+1}^{U(i)}1/√(d_i d_j).",
    "progress_signal": "The radius is the least t with max_{0≤i<p}(U^t(i)−L^t(i)+1)≥M: lifted balls are intervals with those endpoints. Iterate by doubling on residues, retaining displacements, and compare the resulting integer with R exactly."
  },
  {
    "idea": "Prune complete path and cycle joins of bags, including split, independent, clique, and regular layers.",
    "why": "These proposed searches admit a common exclusion, even with arbitrary internal bag edges. Keep the partially joined bridge family separate: completeness of each interbag join is essential here.",
    "compute": "For N even bags of sizes a_i, let t_i be the sum of neighboring bag sizes, b the number of bag joins, and P=∏_{i~j}2a_i a_j/√(t_i t_j), one factor per join. Then 2R≥b+ln P. Indeed, on join ij average x≥1+ln x for x=2a_i a_j/√(d_u d_v). A vertex of internal degree h in bag i costs at most ln(1+h/t_i)/a_i≤h/(a_i t_i) in this log bound. Internal edges repay that cost since their endpoint degrees are at most t_i+a_i−1≤a_i t_i.",
    "progress_signal": "The radius is N/2 in both constructions. On a cycle, P=∏_i(2a_{i−1}a_{i+1}/t_i)≥1, so 2R≥N. On a path, P=2√(a₂a_{N−1})∏_{i=2}^{N−1}(2a_{i−1}a_{i+1}/t_i). Every factor in the product is at least one. A widened second or penultimate bag gives P≥2√2; any other widened interior bag gives two factors at least 4/3. Thus P>e and 2R>N. No repetition count can violate the bound."
  },
  {
    "idea": "Prune bicliques and their Cartesian products with periodic independent-bag even cycles, including prisms.",
    "why": "The proposed product search also has an exact exclusion. A lower bound from just the edges in the cycle direction settles all but one small motif case.",
    "compute": "For one even period p≥4 of sizes s_i put d_i=s_{i−1}+s_{i+1}. Since d_i+c≤(2+c)s_{i−1}s_{i+1}, AM–GM gives Σ_i s_i s_{i+1}/√((d_i+c)(d_{i+1}+c))≥p/(2+c). For factor K_{a,b}, write T=a+b and r=1 if min(a,b)=1, else 2. The cycle-direction contribution per period is at least p[a/(2+b)+b/(2+a)]≥2pT/(T+4). This is at least p/2+r for T≥4, for T=3, and for T=2 with p≥6.",
    "progress_signal": "For T=2,p=4 the one-period cycle factor is K_{x,y}, x,y≥2. Its prism has R=x/(y+1)+y/(x+1)+2xy/√((x+1)(y+1))≥4>3=rad. In every case k periods multiply R by k while rad=kp/2+r. Bare bicliques likewise have R=√(ab)≥r, with equality at K_{2,2}."
  },
  {
    "idea": "Prune all trees using the first leaf attached to a diameter path.",
    "why": "The two tree proposals are one proof, not two searches. It rules out every nonpath tree, independently of order.",
    "compute": "Grow the tree from a diameter-D path, preserving its diameter and hence rad=⌈D/2⌉. Attaching a leaf at degree d increases R by at least √(d+1)−√d>0, since the sum of the old neighbors’ reciprocal square-root degrees is at most d. The first attachment is internal, so d=2. For D≥2 the starting path has R=(D−2)/2+√2.",
    "progress_signal": "Every nonpath tree therefore has R−rad≥√3−3/2>0. For fixed D≥3 the sharp first attachment is one step from an endpoint, where the old neighbor-weight sum is largest. Odd-order paths themselves have gap √2−1>0."
  }
]
