[
  {
    "idea": "Split a last-level prefix across a central edge. Let b=Δ−1≥2. Join two roots whose halves are full b-ary trees through height h≥1. Of the L=b^(h+1) next-level slots in each half, fill the first a and c, with 0<a,c<L≤a+c and b dividing a. Compare T=(a,c) with C=(L,a+c−L), rooted at the full half's hub with the opposite hub first. Start at (b,h,a,c)=(3,1,6,6), on 20 vertices.",
    "why": "This merges the expanded double brooms, split pruning groups and independently filled halves. The degree sequence is unchanged. The height-one bristle cases need at most eight distance-quotient cells, and near-full halves can be tested cheaply even at large heights.",
    "compute": "Use one exact test throughout the search. For X=T,C and rational z>0, compute bottom-up at each degree-d vertex: p=z+d−Σ_c 1/p_c, g=2−d+Σ_c g_c/p_c, e=g²/p+Σ_c e_c. Set F_X(z)=e_root−(n−1). This eliminates τᵀ(zI+L_X)⁻¹τ−(n−1), where τ_v=2−deg(v) and L_X is the Laplacian. By 2D(X)⁻¹=ττᵀ/(n−1)−L_X, F_X is strictly decreasing with unique positive zero 2/ρ(X). Prefix filling gives O(h) distinct subtree computations per evaluation.",
    "progress_signal": "A parameter tuple and rational z with F_T(z)>0>F_C(z) certify ρ(T)<2/z<ρ(C). After the 20-vertex case, test (a,c)=(L−b,L−1), where only b+1 vacancies distinguish the placements."
  },
  {
    "idea": "Move one vertex across depths near an exact tie. Fill a Δ-ary tree through height h≥2, then give b=Δ−1 children to each of its first m depth-h leaves, obtaining H. For addition, C extends the next unexpanded leaf; T extends a newly created leaf instead. For deletion, C removes the last newly created leaf; T removes a depth-h leaf in a wholly unexpanded root branch instead.",
    "why": "At m=k=b^(h−1), the first root edge joins two identical perfect halves. Both comparisons tie by an automorphism, despite the different depths from the original root. Testing m=k−1 and k+1 breaks this symmetry by just one sibling group.",
    "compute": "Evaluate F from the first entry on each modified tree, caching perfect subtrees. Only the fill boundary and modification paths need separate updates, giving O(h) distinct subtree computations. For the subdivision variant, subdivide an internal edge on the path to a newly created leaf in T; keep the addition comparator, since extending a leaf is isomorphic to subdividing its pendant edge.",
    "progress_signal": "Use equality at m=k as a control for the pendant additions and deletions, not for internal subdivisions. At m=k±1, record the operation, both sites and a rational z with F_T(z)>0>F_C(z); the tie itself is not a counterexample."
  },
  {
    "idea": "Transfer a prefix of leaves between root branches at the same depth. Above a tree full through height h≥2, each root branch has B=b^h new slots, b=Δ−1. Start with C's consecutive breadth-first fill and transfer the final ℓ leaves of one branch to vacant slots of another, preserving a prefix in each. First test b=2, h=2 and branch occupancies (4,1,0)→(3,2,0).",
    "why": "This merges the full-versus-partial branch deletions, deficient-block exchanges, competing same-depth pendant subdivisions, split limbs and whole-star transfers. They all change branch occupancy without changing level sizes. Taking ℓ=1 tests a single leaf; taking ℓ=b at sibling boundaries moves a whole star without changing degrees.",
    "compute": "Use F on the two prefix trees. For alternative single-leaf deletions from one host, an independent exact shortcut is to fix both leaves as singleton cells and group the remaining vertices by rooted symmetry. Build Q_ij as the sum of distances from one i-representative to cell j. Deleting the corresponding singleton row and column gives the survivor quotient: leaf deletion changes no surviving distance, and the quotient Perron vector lifts.",
    "progress_signal": "Prioritize ℓ=1 with nearly equal recipient and donor occupancies, then ℓ=b. Certify a reversal by the F sign test or by disjoint rational Sturm intervals for the two quotient Perron roots, with T's interval strictly lower."
  },
  {
    "idea": "Vary the common ancestor of two missing caps within one root branch. In the full radius-R ball, delete the depth-R descendants of two depth-a vertices, 3≤a<R. In C choose the last two such vertices, which are siblings; in T choose a pair with common ancestor at depth t, 1≤t≤a−2. The t=0 case is already a root-branch transfer.",
    "why": "This isolates a placement change below the root. With m=b^(R−a) leaves per cap, the unordered distance sum increases by exactly 2m²(a−1−t). Taking a=R−1 and t=a−2 keeps that penalty at just 2b² as the tree grows; its sign does not settle the spectral comparison.",
    "compute": "Evaluate F on the marked paths to the cap roots, caching intact regular subtrees by height. Only O(R) distinct subtree computations are needed per rational evaluation.",
    "progress_signal": "Start with (b,R,a,t)=(2,4,3,1), then increase R with a=R−1 and t=a−2. A reversal requires a rational F separator, not merely the exact distance-sum gap."
  },
  {
    "idea": "Spread terminal children uniformly on each side of a central edge. Join two full b-ary halves through depth h−1, h≥2. Give every terminal parent u children on one side and v on the other. Test (u,v)=(b−1,s) for 2≤s<b and (u,v)=(q,q) for b/2<q<b. In C give all terminal parents b children on the first side, and do so only in the first u+v−b branches on the second.",
    "why": "Unlike prefix transfers, this changes branching at many parents while preserving the number of vertices in each shell about the central edge. At (b,h,u,v)=(3,2,2,2), spreading lowers the maximum distance row sum but the exact comparison is ρ(C)<65<ρ(T). That case favors the conjecture.",
    "compute": "Group by side and depth, splitting the comparator's second side into extended and unextended branches. The distance row-sum quotients have O(h) cells independent of b. Isolate their largest roots by Sturm arithmetic, or evaluate F with child multiplicities.",
    "progress_signal": "Skip the settled 20-vertex case. Test h=2 with unequal u,v and with larger b first; require a rational separator in the opposite direction from the known comparison."
  },
  {
    "idea": "Test level-regular trees with one deficient branching level. At height h≥3, either give the root r children, 2≤r≤b, and every other internal vertex b children, or give the root b+1 children and reduce branching only at depth h−2 to r, 1≤r<b. Compare with consecutive breadth-first filling at the same n and Δ=b+1.",
    "why": "One cell per depth suffices for the challenger. Root deficiency preserves the comparator's degree sequence; deficiency near the fringe instead tests whether uniform branches compensate for extra deep vertices. The supplied height-three examples favor C in both variants.",
    "compute": "Use a depth quotient for T. For C use F with repeated child subtrees counted by multiplicity; only one prefix can be partially filled at each depth. Both trees therefore need O(h) distinct subtree computations per evaluation.",
    "progress_signal": "Start with the smallest deficiency: r=b at the root or r=b−1 near the fringe. Skip the settled b=2,h=3 examples. Report a counterexample only with parameters and an exact separator."
  },
  {
    "idea": "Finish the finite shortest-spine subcubic caterpillar check. On a path of m vertices attach two leaves at each endpoint and one at each interior vertex, then remove one leaf at site j, 1≤j≤ceil(m/2). Compare against the complete degree-3 tree C on 2m+1 vertices.",
    "why": "Unlike tripods, which the supplied bounds already exclude, these caterpillars have unresolved small cases. Their long spines make them lower-priority candidates, but the remaining search is finite.",
    "compute": "The unordered distance sum is W=m(2m²+9m+1)/3+2(j−1)(m−j). Thus ρ(T)≥2W/(2m+1)>2m²/3, while ρ(C)≤4mH for H=ceil(log₂((2m+3)/3)). This excludes every m≥30. For 5≤m≤29, group sibling leaves and compare the two quotient Perron roots exactly by Sturm isolation, checking common roots for equality.",
    "progress_signal": "There are only 219 remaining (m,j) pairs up to reflection. Either produce a pair with strictly separated roots in the counterexample direction, or close the entire family with exact comparisons."
  }
]
