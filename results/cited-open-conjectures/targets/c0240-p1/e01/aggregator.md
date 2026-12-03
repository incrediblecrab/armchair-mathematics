[
  {
    "idea": "Start with four-point complements: take D={0,a,b,c} in Z/n and B=G∖D. Anchor a repeated pair of omitted points.",
    "why": "Writing members as G∖X, compatibility is exactly X∪Y⊆D+t for some t. A family omitting at most one point per member has at most 1+|D−D|≤14 members. To beat 16, some X therefore contains a pair, which can be translated to P={0,δ}. If only one block D+t contains P, the whole family lies under that block.",
    "compute": "For each δ with at least two distinct blocks containing P, form vertices from all subsets of those blocks. Join X,Y when their union fits in any translate of D, not just an anchored one. There are at most 4+4(16−4)=52 vertices. Cache graphs by the equality pattern of the 20 unordered triple sums from D.",
    "progress_signal": "A 17-clique with n,D and a covering shift for each pair is a counterexample. If every anchored clique has size at most 16, the fixed-block family proves the exact maximum is 16 for that D."
  },
  {
    "idea": "Merge the Fano cones, four-cone star repair and bounded-deletion patches into one selected-shift search. Start with seven shifts and D=G∖B a union of at most three cyclic intervals.",
    "why": "For P={0,1,3} in Z/7, the lines L_i=i−P meet pairwise. Accepting any S that contains B+t_j for every j on some L_i is therefore valid. The seed n=7, D=P, t_j=j gives exactly eight members, tying 2^|D| without a common translate. Uniform widening falls short; asymmetric perturbations are the useful search.",
    "compute": "First count the seven cones by inclusion–exclusion: the term for a nonempty line collection I is (−1)^(|I|+1) times 2^|⋂(D+t_j)|, intersecting over labels j on those lines. Sweep interval endpoints for the exponents. For a stronger test on the same parameters, use up to nine selected shifts: superset Möbius inversion of M(J)=2^|⋂_{j∈J}(D+t_j)| gives the number of sets with each exact witness mask J. Find a maximum-weight clique of nonempty masks, joining masks that intersect.",
    "progress_signal": "A cone count or clique weight strictly above 2^|D| wins. The clique test includes the proposed star repairs and deletion patches, so a failed optimum rules them all out for those selected shifts. The eight-member seed is not a counterexample."
  },
  {
    "idea": "Search two-star trades for a cyclic B with k runs, starting with small k and varying the run and gap lengths.",
    "why": "For U=B∪(B+1), the sets X=U∖B and Y=U∖(B+1) both have k points. Thus the trade costs exponentially in the number of runs, not in n or |B|. A successful trade has a short Hall-deficit certificate.",
    "compute": "Build a bipartite graph on nonempty masks R⊆X and Q⊆Y. Put an edge exactly when U∖(R∪Q) contains no translate of B, tested by whether ((G∖U)∪R∪Q)−B covers G. Compute a maximum matching of size ν. Deleting a minimum vertex cover and leaving coordinates outside U free gives exactly 2^(n−|B|−k)(2^(k+1)−1−ν) members.",
    "progress_signal": "The strict test is ν<2^k−1. Report the run and gap lengths and a set of masks L with |N(L)|<|L|; the gain over the star is then at least 2^(n−|B|−k)(|L|−|N(L)|)."
  },
  {
    "idea": "Extend the pair-anchor search to structured six- and seven-point complements. For six points use {±a,±b,±c}, {0,1,2,a,a+1,b}, or {0,1,3}∪({0,1,3}+a); for seven use {0,1,2}∪{a,a+s,a+2s,a+3s}. Require distinct residues.",
    "why": "Repeated differences give anchors with alternative witnesses. Full-fibre lifts need no separate search: label the m positions in each fibre. The hole projections onto individual layers, over all members and layers, form one compatible base family K, because a lifted witness covers every layer. The lifted family has size at most |K|^m, so a lifted violation already gives a base violation.",
    "compute": "For d=|D|, singleton-only holes give at most 1+|D−D|≤d(d−1)+2 members. Otherwise use the anchored graph from the four-point search; with r distinct anchored blocks it has at most 4+r(2^d−4) vertices. For a strict-gain search discard any hole set having only one placement. Test affine-equivalent parameters only once.",
    "progress_signal": "The targets are 65 and 129 members. The enlarged-Singer-line variant can be dropped: for D=L∪{e}, overlap three requires e±t∈L, possible for at most one pair ±t by uniqueness of Singer differences. Thus each block has at most M=1+d+binom(d,2)+2 multiply placed masks. At most three blocks contain an anchor pair, giving at most 4+3(M−4)≤2^d for d≥6. For d=5, two blocks already give at most 32; if every omitted pair has three placements, those pairs are edges of one 13-cycle, allowing no triples and at most 27 masks."
  },
  {
    "idea": "Test punctured four-row complements only at fibre sizes h=1,2,3. In Z/(qh), with q≥7 prime, take A={0,1,2,b} modulo q and D=π⁻¹(A)∖{0}.",
    "why": "If one member's holes occupy four rows, those rows force the row block for the whole family. Inside its four rows the members must pairwise intersect, since the outside has only |B|−1 points. Complementary pairing bounds the family by 2^(4h−1). Otherwise every hole support occupies at most three rows.",
    "compute": "Translate one nonempty hole set to touch row 0. Enumerate subsets of the at most 16 row triples inside A−a, a∈A. Test each union, including self-pairs: it must lie in rows A+i and leave some point of row i uncovered. For h≥5 the candidate count 16·2^(3h) is already at most the benchmark. For h=4 anchor a largest support of s≤3 rows: Cauchy–Davenport gives at most 5−s blocks, each contributing at most Σ_{j≤s} binom(4,j)15^j candidates. This bounds the count by 29822<32768.",
    "progress_signal": "For the remaining h, a clique larger than 2^(4h−1) wins. Record the uncovered point for every pair: it is the actual translation witness, not merely a compatible row index."
  },
  {
    "idea": "Solve the nine-row crossed-coset family exactly for h=2,4,5,7,8,10,11. In Z/9 × Z/h use D=({0,1,3}×Z/h)∪({2,5,8}×{0}) and B=G∖D.",
    "why": "This is a finite list with an unrestricted optimum, not just a profile search. For h≥13, three rows containing at least two holes force the three full rows of a placement. In a noncanonical family such members contribute at most 2^(3h); members with at most two such rows contribute at most 27(h+1)(1+7h)2^(2h). Their sum does not beat 2^(3h+3).",
    "compute": "Generate all intersections K of nonempty collections of translates of D. In increasing size compute w(K)=2^|K|−Σ_{L⊊K}w(L) over this closure. This counts holes whose containing translates intersect exactly in K. Join K,L when their union fits in a translate of D and maximize clique weight.",
    "progress_signal": "A clique weight above 2^(3h+3) supplies the family by taking all hole sets in the selected classes. Equality for all seven h settles this entire parameter family."
  },
  {
    "idea": "Test complements of two Singer lines: D=L∪(L+d), B=G∖D. Start with L={0,1,3,9} in Z/13 and d=1, then test inequivalent shifts for q=3,4,5,7.",
    "why": "Adjacent blocks share an entire line, so many holes have genuinely different placements. Conversely, a uniquely placed hole set forces the canonical bound. For q≥8 the total number of multiply placed holes is at most v·2^(q+2)+8v²<2^(2q+1), where v=q²+q+1.",
    "compute": "Enumerate subsets of intersections of distinct D-translates and deduplicate them. Group holes H by their exact placement set P(H)={i:H⊆D+i}, weighted by multiplicity. Join classes whose placement sets intersect. The exact optimum is the larger of the maximum clique weight and 2^(2q+1).",
    "progress_signal": "The first target is 129 members. A list of placement classes with total weight above threshold and a common index for every pair is an exact certificate."
  },
  {
    "idea": "Test Singer lines as B itself, first B={0,1,3,9} in Z/13, then the order-four and order-five planes.",
    "why": "This is different from taking holes in a union of lines. Here two members must contain the same line. Only q=3,4,5 remain: if the minimum witness count is one, the family fixes a line; otherwise counting pairs of distinct contained lines bounds its size by 2(v−1)2^(v−2q−1), at most the canonical size for q≥7.",
    "compute": "Generate distinct unions U of lines. In decreasing size compute w(U)=2^(v−|U|)−Σ_{W⊋U}w(W) over generated unions. Join nonempty unions whose intersection contains a line. Maximum clique weight is the unrestricted optimum. Multiplier orbits can be tried first for speed, but a failed orbit-restricted search is not an upper bound.",
    "progress_signal": "The strict thresholds are 512, 65536 and 33554432 for q=3,4,5 respectively. Report clique unions, weights and shared line indices."
  },
  {
    "idea": "Test witness-count trades for two unequal parallel runs of lengths 2≤a<b<m in adjacent rows of Z/m × Z/3, with gcd(m,3)=1.",
    "why": "This avoids clique optimization. With n=3m, retain star members having more than r witnesses and admit outsiders having at least n−r, where 1≤r<n/2. Star members share witness 0; every other admitted pair has witness counts summing to more than n.",
    "compute": "Count sets with j witnesses by N_j=[z^j]trace(M(z)^m). A state records the three trailing run lengths capped at b. Appending a binary column updates the lengths and contributes z^w, where w counts adjacent row pairs whose updated lengths reach a and b respectively. One polynomial computation tests every r.",
    "progress_signal": "Report m,a,b,r and a positive integer Σ_{j=1}^r j(N_{n−j}−N_j). This equals n times the gain over the fixed star; a nonpositive value rejects that trade only."
  },
  {
    "idea": "Group the remaining punctured lifts as D=(R×Z/m)∪(E×{0}) in Q×Z/m, with coprime factor orders. First use Q=Z/13, R={0,1,3,9}, E={2} or {2,4,10}; then use Q=Z/3 × Z/4, R={0}×Z/4, E={(1,0),(1,1),(2,0),(2,2)}.",
    "why": "The same exact profile test handles all three. Outside the full fibres R+u, a pair's combined holes must lie over E+u at one common height. Checking only their occupied fibres would give false witnesses.",
    "compute": "Record each fibre as empty, singleton at zero, singleton at a nonzero height, or containing at least two holes. Partition nonzero singletons by equal height. For each profile pair, including self-pairs, enumerate all realizable matchings of their height classes. Require a passing shift u for every matching. A profile with k nonzero height classes and h multiple-hole fibres has weight (m−1)_k(2^m−m−1)^h, with falling factorial notation. Maximize clique weight on self-compatible profiles.",
    "progress_signal": "A weight strictly above 2^(m|R|+|E|) certifies a counterexample for the reported m. Once m≥2|Q|+1 the profile graph is fixed and only weights change. A failed search bounds this profile construction, not arbitrary families."
  }
]
