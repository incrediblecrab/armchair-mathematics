[
  {
    "idea": "1. Exhaust all nontrivial Petersen subdivisions with at most 396 symmetry-reduced tests.",
    "why": "This gives a whole-family decision at low cost: every seed has at most 25 vertices. Lengthening an edge by two preserves a colouring because two distinct 1-colours can be inserted in an order compatible with its endpoints, and no old distance decreases.",
    "compute": "Test every vector in {1,2}^15 except all 1, plus one single-3 subdivision for the all-odd case. Canonicalize under permutations of the five Petersen labels. Burnside gives (2^15+25·2^9+50·2^5+44·2^3)/120 = 396 binary orbits; the single-3 seed replaces the all-1 orbit. For each seed enumerate disjoint C,D at pairwise distances at least 3,4 respectively, and test whether deleting C∪D leaves a bipartite graph.",
    "progress_signal": "A length vector and an odd cycle in the remainder for every admissible C,D certify a counterexample. A successful bipartition for one pair per seed excludes every nontrivial subdivision."
  },
  {
    "idea": "2. Close the finite set of boundary states for bridge trees of subdivided Petersen blocks.",
    "why": "This tests arbitrary branching and depth using blocks of at most 13 vertices. A bridge exposes exactly the critical conflict: two radius-3 vertices, each one step from its port, cannot coexist across it.",
    "compute": "At each node of a subcubic tree, subdivide a distinct Petersen edge for each incident tree edge and bridge the corresponding subdivision vertices. Enumerate block colourings. At a port record its colour and a=min(2,d(port,C)), b=min(3,d(port,D)), capping absent colours at the same bounds. Profiles match iff port colours differ, a+a′+1>2 and b+b′+1>3. No path of length at most three crosses two bridges. Close the attainable profile sets under one- and two-child attachments, retaining a construction for each set. After dominance pruning and exchange of the two 1-colours, there are at most 120 sets.",
    "progress_signal": "Two attainable sets with no compatible pair reconstruct an explicit uncolourable tree of blocks. Closure with every pair compatible excludes the entire family."
  },
  {
    "idea": "3. Pair modified odd generalized Petersen lobes across one bridge.",
    "why": "Start with the nine-vertex lobes obtained from Petersen. Each lobe needs only 48 feasibility bits, and its table can be compared with every previously computed table without searching the joined graph.",
    "compute": "In GP(n,2), with outer edges u_i u_{i+1}, inner edges v_i v_{i+2}, and spokes u_i v_i, take odd n≥5. Delete u_0, retain one former neighbour as root, and join the other two. For s=(1,1,2,3) and each integer vector 0≤t≤s, compute F_L(t) by exact colouring search, forbidding colour j at root distance less than t_j. Lobes L,R joined at their roots are colourable iff some t satisfies F_L(t) and F_R(s−t): every cross-bridge distance is the sum of the two root distances plus one.",
    "progress_signal": "Give both lengths, both root choices, and the two exhaustive tables with all 48 compatibility tests false. A failed pairing is conclusive even if both isolated lobes are colourable."
  },
  {
    "idea": "4. Test single-seam Petersen rings with a run of triangle-expanded blocks, retaining both expansion sites.",
    "why": "The two proposals are not identical: with the edge p=12, q=34 deleted, site 35 is adjacent to p, whereas site 13 is adjacent to neither terminal. Both variants admit the same small transfer calculation.",
    "compute": "Use Petersen two-subset labels, adjacent when disjoint. Let B=P−pq and form T by replacing the chosen site with a triangle, one former neighbour per corner. For each block enumerate the Boolean relation F between its p and q profiles: entry j is nearest colour-j distance capped at s_j, for s=(1,1,2,3). There are at most 48 profiles. Set J[h,g]=1 iff h_j+1+g_j>s_j for all j. For m copies of B followed cyclically by n copies of T, m,n≥1, compute the Boolean trace of (F_B J)^m(F_T J)^n. Terminal separation is at least four, so no additional seam tests are needed.",
    "progress_signal": "A site and positive pair (m,n) with zero trace certify failure. Testing both power sequences through their first repeats decides all positive pairs for that site."
  },
  {
    "idea": "5. Merge reversible two-spoke Petersen necklaces, twisted rings, permuted-rung ladders, and their capped-path variant into one block search.",
    "why": "The open ladder is the same two-pentagon block under relabelling. Its two disjoint pentagons each need a higher colour. Ring closure and end caps impose different constraints, but the expensive block-colouring enumeration is shared.",
    "compute": "Use pentagons x_i x_{i+1}, y_i y_{i+2} modulo 5 and spokes x_i y_i only for i=2,3,4. The port pairs are (x_0,x_1) and (y_0,y_1); allow reversed blocks. Enumerate valid labelled block colourings. For each seam matching, retain a pair of states iff depth-three BFS in the joined two-block graph finds no forbidden equal-colour pair, including within-block shortcuts. This is exact because opposite port pairs are at distance at least three. In a ring, simultaneous reflection i↦1−i moves seam swaps to one closing twist. For a path, use P minus one edge as each cap, with the deleted edge's ends as ports.",
    "progress_signal": "For a ring, give the orientation word, closing twist and zero Boolean trace. For a path, give the word and successive reachable sets ending with no compatible cap colouring. Memoizing reachable sets decides whether any capped word fails."
  },
  {
    "idea": "6. Test rings cut at an induced matching of two Petersen edges.",
    "why": "Unlike the two-spoke cuts, these cuts leave all four ports pairwise nonadjacent. This makes single-edge seam checks exact and bounds the transfer dimension by 289.",
    "compute": "Set L=(12,13), R=(34,24) and delete L_i R_i for i=1,2. Enumerate valid block colourings and record H between their ordered L and R pairs of capped nearest-colour profiles. Each port has at most 17 profiles. Let J_σ match right port i to left port σ(i), requiring the two profile distances plus one to exceed the colour radius for every port and colour. For n≥2 and closing permutation τ equal to identity or swap, compute the Boolean trace of (H J_id)^(n−1) H J_τ. A path using two joining edges has length at least four.",
    "progress_signal": "An explicit (n,τ) with zero trace certifies failure; repetition of the ordinary Boolean powers without a failing closure excludes all lengths for both twists."
  },
  {
    "idea": "7. Search odd GP(n,2) directly with one parameter-independent transfer graph.",
    "why": "Every pentagon u_i,u_{i+1},u_{i+2},v_{i+2},v_i must meet C∪D. These overlapping constraints persist with increasing n, although the six-column search is larger than a single-port transfer.",
    "compute": "Use odd n≥7, excluding Petersen. A column records the colours of (u_i,v_i). In the integer-indexed graph, enumerate forbidden equal-colour pairs by BFS to the colour radius. All forbidden offsets are at most six. Build a Boolean transfer T on legal six-column words, shifting by one when the resulting seven-column word passes all tests. A colouring modulo n is exactly a closed walk of length n: short paths lift to integer indices and no nonzero tested offset identifies a vertex with itself.",
    "progress_signal": "Give an odd n≥7 and an all-zero diagonal of T^n. Alternatively, iterate odd powers from T^7 by multiplication by T²; a repeat with no zero diagonal excludes the whole family."
  },
  {
    "idea": "8. Search capped paths of Petersen fragments with three-edge permutation joins.",
    "why": "This has the widest boundary and is best tried after the smaller transfers. Its distinctive feature is port 45, shared by both sides of a middle block: along a chain of these ports, separation three is legal for C but forbidden for D.",
    "compute": "Take x=12, y=13, caps P−y and P−x, and middle blocks P−{x,y}. Join R=(24,25,45) to the next L=(34,35,45) by a permutation at each step, using identity at the final cap. Mark precisely the vertices with a D neighbour. Enforce unequal adjacent colours, at most one neighbour of each of C and D per vertex, and no edge with both ends marked. These tests are exact on this triangle-free graph. Enumerate transfers recording colours and marks at both ends of all three cut edges; propagate the left-cap states through each permutation to the right cap.",
    "progress_signal": "A nonempty permutation word and its reachable-state sequence with no accepting right-cap state certify a counterexample. Periodic words can be tested by Boolean powering. No supplied word or parameter already has a certified failure."
  }
]
