[
  {
    "idea": "Exhaust the asymmetric order-14 profile by removing its unique vertex z with both degrees above three.",
    "why": "This tests an entire surviving profile without assuming symmetry, a heavy forest, or a cut shape. No supplied result challenges the k=2 theorem or gives a counterexample for k≥3; the unrestricted k=3 exclusion through order 13 still awaits independent replay at orders 10–13.",
    "compute": "Take six outdegree-3 vertices A and seven indegree-3 vertices B. Fix a two-edge matching as the only A→B arcs, up to relabeling. All other outdegrees are 4; all other indegrees are 4 except one 5. Enumerate loopless cores H and let their degree deficits determine O=N⁺(z) and I=N⁻(z). Require H strongly 2-connected. For each core deletion S of size at most two, O must hit every source SCC of H−S and I every sink SCC. Each contact must be a unique hit somewhere. For each old heavy arc e, at least one of the same connectivity tests must fail on H−e with unchanged contacts. Discard heavy witness cuts with both A∩U and B∩W nonempty.",
    "progress_signal": "Independently replay the order-10–13 counts as a control. Report core counts by location of the exceptional indegree. A hit needs 14 adjacency rows, connectivity certificates for all 106 deletions, and a sole-crossing cut for each heavy arc. Exhaustion without a hit closes one of eleven order-14 profiles, not the other ten."
  },
  {
    "idea": "Thin the order-14 mixed-cut seed, then repair degrees by allowing nonedge pairings.",
    "why": "There are only 11 heavy entries to thin. An entry that is already removable before pairing cannot become critical by adding diagonal entries, giving a cheap rejection before searching bijections. Unlike a direct lift, thinning can break the seed's split heavy cycles.",
    "compute": "Use outgoing row masks [262,517,97,112,4192,8272,52,15,3586,3456,2944,12298,8344,5129], with bit j denoting head j. Add the diagonal and delete a nonempty matching of heavy entries; start with 7→0. Retain matrices H with |N(X)|≥|X|+3 for 1≤|X|≤11. Solve for a row-to-column bijection p. Every unpaired entry rc needs a tight X containing r, with r the only row hitting c and p(X) contained in N(X) minus {c}. An entry without a possible witness is forced into p; conflicting forced pairs reject H. Output i→v exactly when i≠v and H[i,p(v)]=1.",
    "progress_signal": "Count thinnings surviving expansion, forced-pair consistency, and the no-(3,3) test separately. For any hit, replay all 106 deletions and extract an individual cut for every arc. A negative result covers only the specified thinnings and pairings."
  },
  {
    "idea": "Enumerate unequal-block column splices, starting with the 15,792 eight-by-fourteen pairings.",
    "why": "This is a small, fixed-cost search. Equal-type column exchanges preserve all degree pairs and the split heavy forest, while changing bypasses. Many port triples can be rejected without choosing partners.",
    "compute": "Use the path-forest seed with outgoing masks [140,352,25,529,98,70,42,14337,1539,5380,2572,12432,10384,1376]. For the eight-vertex block, take two complete bidirected four-vertex classes, omitting 0→1, 1→2, 2→0 in each. Add aᵢ→bᵢ for i=0,1,2; give b₀,…,b₃ respective A-neighborhoods {a₀,a₁}, {a₁,a₂}, {a₂,a₃}, {a₀}. Exchange three incoming columns of matching degree type. Reject port sets if a retained heavy arc has three disjoint bypasses avoiding all redirected arcs. The larger variant uses the two listed 14-vertex seeds: first swap heads of (2→5,11→1) and of (3→6,13→0) in the mixed-cut seed, then exchange three or four ports by independent equal-indegree bijections in the two directions.",
    "progress_signal": "For the small search, report pairings surviving the bypass screen and the maximum number of simultaneously critical heavy arcs among strong completions. A hit requires 17/17 and all 254 connectivity checks. The larger variant requires 21/21 and all 407 checks."
  },
  {
    "idea": "Plant tight blocks in a bipartite matrix before choosing the diagonal matching, starting at k=3, n=14.",
    "why": "The order-14 construction gives two tight shores whose external neighborhoods are disjoint after pairing. It does not repeat the excluded construction with a common three-vertex separator. The same computation supports a larger k=4 search with four heavy entries protected in advance.",
    "compute": "At k=3 split rows and columns 5|3|6. Allow entries only in the leading 8×8 and trailing 9×9 blocks; match the three middle rows to private columns on both sides, none to a middle column. At k=4 use row blocks X,Y of sizes 10,12 with neighborhoods P∪Z,Q∪Z of sizes 14,16, where |P|=6, |Q|=|Z|=8. Plant four distinct Z columns with singleton contacts, two on each side, on distinct rows; require their endpoints to have degree at least six and forbid matching those entries. In either case enforce |N(I)|≥|I|+k for 1≤|I|≤n−k. Mark rc if a tight I contains r as its only row hitting c. Seek a perfect matching containing all unmarked entries and avoiding degree-(k+1) to degree-(k+1) pairs.",
    "progress_signal": "A conflict among forced matching entries or a Hall-deficient set rejects a matrix exactly. For a hit, emit the matrix, matching p, and a tight I per unmatched entry rc. Deleting p⁻¹(N(I)) minus I and {p⁻¹(c)} leaves exactly k−1 deleted vertices and makes rc the sole exit from I."
  },
  {
    "idea": "Enumerate the 2²¹ normalized two-sheet signings of the path-forest seed with two cuts pinned.",
    "why": "Four lifted heavy arcs have witnesses before search. Use the path-forest seed, not the mixed-cut seed: the latter's split heavy four-cycle lifts to cycles under every signing, precluding minimality.",
    "compute": "Use U={7,11,12}, W={1,5,6}, S={4,13}. Lift u→v on sheet i to sheet i XOR s(u,v). Pin sign zero from U into U∪S and from W∪S into W. These 22 pins and six sheet-label normalizations leave 21 bits. Deleting S on one sheet protects its sole exit from U and sole entry into W. Reject a signing if three internally disjoint base bypasses of a heavy arc all have that arc's parity. Check all 407 vertex deletions on each surviving lift.",
    "progress_signal": "Two of ten heavy orbits are protected. For each remaining orbit, delete one representative arc, not its mate, and find a two-vertex separator blocking tail-to-head reachability. A sign mask and eight further representative cuts suffice once connectivity is certified."
  },
  {
    "idea": "Rebuild two ports of the k=4 cubic line-graph host while retaining its 16-vertex core.",
    "why": "Fixed-core bypass counts prune whole sets of port assignments. Two ports allow a different test from the excluded prism exchanges: they can interrupt two different bypasses of the same arc.",
    "compute": "Decode graph6 KHaKAD@CH_`o, number edges lexicographically from zero, bidirect the line graph, and enumerate oriented perfect matchings of nonadjacent vertices. Try ports {9,16} first, then other pairs. Rebuild port incidences subject to final degree pairs (4,5) or (5,4). For each core arc xy, compute the maximum number b of internally disjoint bypasses in H−xy. If r ports give paths x→port→y, reject whenever b+r≥4. For each deletion set of size at most three, add surviving ports to the SCC condensation of the surviving core and test strong connectivity.",
    "progress_signal": "Count cores rejected before port completion and completions surviving the bypass bounds. A hit must pass all 988 deletion checks and make each arc a strong bridge after some deletion avoiding its endpoints."
  },
  {
    "idea": "Raise the mixed-cut seed to k=4 with three independent new vertices.",
    "why": "The old graph is fixed, so candidate separators for every old arc can be computed once. Its documented bypasses sharply constrain the new contacts rather than merely scoring a finished graph.",
    "compute": "Give each old vertex two incident arcs to the new vertices so its final degree pair is (4,5) or (5,4). Require both degrees at least four, but not both four, at each new vertex. Enumerate modulo permutations of the three new vertices. For each old arc xy, precompute all old sets Q of size at most three blocking x→y after removing xy. Any completed witness must intersect the old vertices in such a Q. In particular, for 7→0 the entire separator must be {1,2,x} with x in {3,5,13}; reject contacts restoring a bypass under all three choices.",
    "progress_signal": "Track how many contact assignments preserve at least one separator per old arc simultaneously. A counterexample requires all 834 connectivity checks and a sole-crossing cut for each of the 77 arcs, including the new contacts."
  },
  {
    "idea": "Use sparse three- or four-sheet switches so departures from each sheet have individual cut certificates.",
    "why": "Deleting the other two departure tails protects a chosen departure. The three-sheet case gives a finite search on a fixed seed; the costlier four-sheet case protects half its heavy arcs but must vary light arcs to break a known bypass.",
    "compute": "First use the path-forest seed on three sheets. Choose four ordered arcs with distinct tails and distinct heads, assigning permutations (012),(01),(12),(20), respectively; all others are fixed. Reject if a fixed heavy arc has three disjoint bypasses inside one sheet. For four sheets, retain the seed's heavy arcs and the sole exit 7→0 from {7,11,12} and sole entry 8→1 into {1,5,6} after deleting {4,13}. Vary degree-compatible light arcs; switch only 8→0, 9→2, 10→3 using independent derangements. Before trying the 9³ triples, reject any filling retaining all three bypasses of 11→4 with interiors (12), (7,0,3), (13,5,2).",
    "progress_signal": "Count choices surviving the within-sheet bypass screen. The three-sheet family needs 904 connectivity checks; the four-sheet family needs 1,597 and individual cuts for the 20 heavy arcs not protected by construction."
  },
  {
    "idea": "Share a single degree-defect vertex between two sheets instead of duplicating it.",
    "why": "Sharing raises the root from (3,3) to (6,6) without changing any ordinary degree pair. The sheet involution imposes a cheap two-component forest test before connectivity is examined.",
    "compute": "Enumerate 11-vertex bases with five (3,4) vertices A, five (4,3) vertices B, a (3,3) root z, and only the matching a₀→b₀,a₁→b₁ from A to B. Sign ordinary arcs as in a two-sheet lift and attach both ordinary copies to the single z in the original direction. Normalize signs by sheet relabeling. The 20 heavy arcs on 22 split high-degree copies must form two trees, with z⁺ and z⁻ in different trees: otherwise their unique path would be fixed pointwise despite having no possible fixed edge.",
    "progress_signal": "Count bases and normalized signings surviving the two-tree test. A hit is a 21-vertex graph passing all 232 connectivity checks with a separator for each individually removed heavy arc."
  },
  {
    "idea": "Plant cyclic-interval expansion witnesses before pairing, trying k=4 before k=5.",
    "why": "This searches for simultaneous heavy-arc certificates rather than re-pairing a graph whose removable entries are already fixed. It ranks below the smaller searches because a negative result excludes only interval-witness fillings.",
    "compute": "At k=4 use 20 rows and columns, ten of each degree 5 and 6 on each side. Require five low-low entries; the margins force 15 high-high entries. At k=5 use 24 rows and columns, twelve of each degree 6 and 7 per side; fix six disjoint low-low entries and make the 18 high-high entries six disjoint three-edge paths. Require a perfect matching using only unequal-degree pairs. For every high-high entry plant a tight cyclic row interval on which its column has that entry alone, or the transposed column witness. Enforce expansion by k on all nonempty row sets of size at most n−k, not just intervals.",
    "progress_signal": "Require 15/15 or 18/18 interval witnesses in one filling with an admissible matching. Emit the matrix, matching and witnesses; verify the contracted digraph on all 1,351 or 12,951 deletion sets, respectively."
  }
]
