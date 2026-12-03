[
  {
    "idea": "Test the 512 six-layer Kneser mask triples first. Vertices are (i,A), with i modulo 6 and A a two-subset of [n], n ≥ 6. Within a layer join disjoint pairs; between layers at cyclic distance j, join when |A∩B| belongs to mask S_j ⊆ {0,1,2}.",
    "why": "Each layer already contains induced cycles of lengths 3 through 6 but no induced P6. Only paths crossing layers can disqualify a mask. The entire family has a small finite parameter range.",
    "compute": "Keep connected masks and test only 6 ≤ n ≤ 12. A P6 uses at most 12 ground labels. Use the same exact game verifier throughout this list: on tuple orbits, seed the capture attractor with collisions, add cop states with some marked successor and robber states with all successors marked, and iterate to stability. Include passes. Stage the three cop moves with the robber frozen, so a transition uses at most five vertices, hence ten ground labels here.",
    "progress_signal": "A hit is a concrete (n,S1,S2,S3), an exhaustive path-extension table with no six-vertex path, and a noncollision region closed under every cop move with a recorded safe reply at every robber turn. Every initial cop triple must admit a robber start in that region with cops to move. If no parameter passes, the family is excluded for all n."
  },
  {
    "idea": "Search four cliques of subset labels, starting with the two surviving size-two templates. In clique i use all s-subsets of [n], n ≥ 2s; between cliques i,j join when |A∩B| belongs to a nonempty mask Mij.",
    "why": "If Mij ⊆ Mih for distinct i,j,h, three cops win: occupy all cliques except j, move cop i into j, and move cop h to a copy of the robber's label. That cop covers every escape into i. At s=2 the three incident masks must therefore be all singletons or all doubletons. Their sizes agree across edges, and each mask occurs on a perfect matching of K4. Up to clique permutations only two templates remain.",
    "compute": "Test both templates for 4 ≤ n ≤ 12, then increase s with n capped at 6s. Use six-set Venn counts for P6 and five-set counts for staged game transitions. A second branch uses red and blue ground sets of size n, four cliques of d-sets with respective red quotas s ≤ a1 < a2 < a3 < a4 ≤ d−s, s ≥ 3, and cross adjacency |A∩B| ≥ s. Use separate counts per colour and cap n at 6d; the mask-inclusion filter is only for the first branch.",
    "progress_signal": "The first 18 template-size pairs settle the entire s=2 branch. In the quota branch four cops are necessary at n ≥ 5d; look for a smaller n where the P6 witnesses disappear but the robber region persists. One cop per clique gives the matching upper bound."
  },
  {
    "idea": "Vary the three forbidden intervals in the four-clique syndrome graph, starting at d=4. Use d-subsets of four colour classes of size n, labelled by F₂², with d < 2n. Equal colour sums form cliques; for nonzero sum difference s, join iff d−|A∩B| is outside I_s ⊆ [2,d].",
    "why": "The seed d=4, n=32, all I_s=[2,4] has cop number four but contains P6. It supplies a robber-side positive control. At d=4 there are only 56 unordered triples of nonempty intervals: colour symmetries permute the three differences. An empty interval is unpromising because it completely joins two pairs of cliques, so two cops dominate.",
    "compute": "For each interval triple test six-set membership counts per colour, restricting repeated clique labels on a candidate path to consecutive positions. Run the three-cop verifier only after path infeasibility. Replace n by min(n,6d) exactly: neither a path nor a staged transition mentions more than six sets.",
    "progress_signal": "Prioritize a change that destroys the seed's path witness, then test for all other P6 types. Only a path-free triple with a closed three-cop evasion region certifies c(G)=4."
  },
  {
    "idea": "Merge the cycle-rooted attachment proposals. Start with an induced C_k, k ≥ 6. For each chosen cycle-neighbourhood S add m vertices (S,i); two distinct attachments use symmetric adjacency tables indexed by S,T and by whether their indices agree.",
    "why": "The cycle is present by construction, while two tables let vertices with the same cycle neighbourhood have different escape moves. At k=6 the single trace {0,1,3} already gives a P6-free starting graph with a claw and induced C4 and C5. This is a path-side control, not a cop lower bound.",
    "compute": "Start with few traces, omit singletons and consecutive pairs because they force P_k, and require connectivity. Prioritize traces witnessing shorter cycles without requiring every cycle to use just one attachment. Enumerate ordered path types by trace and index equality; each possible induced path gives a forbidden assignment of table bits. With k−3 staged cops, m can be capped at k for both tests.",
    "progress_signal": "Record the smallest trace collection and table that survives all path constraints and has no dominating (k−3)-set. The latter is a cheap filter; run the full attractor before reporting a hit."
  },
  {
    "idea": "Use one word-histogram search for the two Hamming families. First test length-d q-ary words adjacent at distances 1 or s, 2 ≤ s ≤ d. Separately test length-2d words adjacent at distance exactly d, d ≥ 2 and q ≥ 3.",
    "why": "The first family has a small complete k=6 search. The exact-half family can be skipped entirely at k=6: its rook path (0,0),(0,1),(1,1),…,(q−1,q−1), with each symbol repeated d times, extends to an induced P_(2q). Append a word with right block (q−1)^d and left block containing both 0 and q−2 but no q−1. It is at distance d only from the last path vertex.",
    "compute": "For distances {1,s}, put h=k−1. Reject d ≥ h+(s−1)floor(h/s): flip fresh coordinates, s every s-th step and one otherwise, to obtain P_k. At k=6 this leaves d ≤ 8. Count coordinates of each equality partition of the named words; these counts determine all distances and are realizable exactly when the partitions use at most q blocks. Staged moves cap q at k. For exact-half also reject 2q ≥ k and d ≥ k; the words (j mod 2)^(d−1) 1^j 0^(d+1−j), 0 ≤ j < d, induce P_d.",
    "progress_signal": "An infeasible path histogram triggers the game test; retain a checkable infeasibility proof and the robber region. The distance-{1,s} verdict at k=6 covers every alphabet size, not just the explicitly tested q ≤ 6."
  },
  {
    "idea": "Test marked Kneser supports, starting at d=3. Vertices are (A,X) with A a d-subset of [n], n ≥ 2d+1, and X an s-subset of A. Join equal supports, disjoint supports, or supports meeting in one element marked by both vertices.",
    "why": "Marking changes escape moves without removing the clique on each support. The entire d=2 branch can be dropped for k ≥ 6: one cop on each support 12, 23, 13 dominates, regardless of marks. Any two-set meeting all three supports is itself one of them.",
    "compute": "For fixed d,s,k enumerate profiles counting each element as outside, unmarked or marked at every tuple position. Cap n at dk for path and staged-game tests. When n ≥ d(d+1), one cop on each of d+1 disjoint supports dominates, so only k ≤ d+3 can violate the bound in that range.",
    "progress_signal": "Begin with d=3, k=6 and partial marking s=1,2. Testing 7 ≤ n ≤ 18 settles both branches at this target for arbitrarily large n."
  },
  {
    "idea": "Test overlapping joins J(d,m,n), starting with d=2. Vertices (A,B) are pairs of d-subsets of [m] and [n], m,n ≥ 2d. Equal-A layers are cliques; across layers join iff A intersects A′ exactly when B intersects B′.",
    "why": "There are no mask choices. The D=binom(2d,d) diagonal vertices (U,U), U ⊆ [2d], dominate: choose U meeting both robber labels if both meet [2d], or disjoint from both otherwise. Thus d=2 has only three targets, k=6,7,8.",
    "compute": "Use independent Venn counts for the two ground sets and cap each size at dk. At d=2 the respective caps are 12, 14 and 16. Test induced paths first; run the (k−3)-cop verifier only on survivors.",
    "progress_signal": "A complete d=2 exclusion costs finitely many size pairs with no table synthesis. If a pair survives both tests, its two ground-set sizes specify the graph without any further choices."
  },
  {
    "idea": "Synthesize the 26-bit grid mask around a dominating K4. For every one- or two-hub subset S add vertices (S,a,b) with hub neighbourhood S. Exterior adjacency depends on the two tag sizes, their intersection size, and the two index-equality bits.",
    "why": "The four hubs give an exact upper target, but their private layers prevent any three hubs from dominating. Shared layers permit escapes that do not enter the hub clique. The mask space is larger than in the preceding searches but admits exact pruning.",
    "compute": "Cap both index sizes at six. Enumerate six-position types from hub or subset tags and two equality partitions. Forbid each mask assignment that realizes a P6; discard masks admitting any dominating triple. On remaining masks use the same types for the staged three-cop game.",
    "progress_signal": "Count path-free masks with domination number four before computing game tables. A surviving mask is a counterexample only if every initial triple also fails the attractor test."
  },
  {
    "idea": "Search folded, weight-restricted binary Hamming graphs. Use subsets X of [n] with a ≤ |X| ≤ b, a < b, joining at symmetric-difference sizes in D ⊆ {1,…,2b} with 1 in D.",
    "why": "This branch can remove induced paths without changing cop number. The full n=b=12, a=0, D={1,2} graph defeats three cops: after a safe start, each cop threatens at most 21 of the robber's 66 two-bit moves. It also contains P6, so the seed itself is not a hit.",
    "compute": "In the current graph, delete a weight layer when one vertex has closed neighbourhood strictly contained in another's. Equal degree within a layer puts the dominator outside it; symmetry supplies a surviving dominator for every deletion. Record the folds and optionally collapse true twins. Use Venn counts for domination witnesses, induced paths and staged moves; n caps at kb.",
    "progress_signal": "Look for a folded core where the last P_k disappears. A fold list transfers a proved cop lower bound only from that same unfolded parameter; after changing weights or distances, recompute evasion."
  },
  {
    "idea": "Modify the four affine banks attached privately to a hub K4. Bank i consists of (u,v) in (F₃^d)². For each bank pair choose which agreement signatures among the four projections u, u+v, u+2v, v give edges.",
    "why": "There is a four-cop seed: number the slopes 0 through 3 and require agreement on slope (i+j) mod 4 for banks i,j. Its escape fibres defeat three cops for d ≥ 2, but it has an induced P6 through two hubs. The seed offers a targeted starting point rather than a blind mask search.",
    "compute": "First forbid pairs of anticomplete exterior edges on four different banks: inserting the two appropriate hubs gives P6. Then test all six-position types. For satellite positions subtract the first point and record the linear relations on the remaining coordinate vectors; a relation kernel is realizable iff its codimension is at most d. Six points need at most ten vectors, so d caps at ten.",
    "progress_signal": "Start at d=2 with masks that chord the hub witness. Surviving the hub filter is not path-freeness: require the full six-position check and either a verified escape invariant for the modified mask or the exact robber region."
  },
  {
    "idea": "Search retractable lifts by threshold. In the four-clique lift, vertices are (i,a,t), a modulo 7; cross-clique residue differences are allowed either on all sheets or only on equal sheets. In the C5/C6 lift, blow up each cycle position to a label clique in each copy; across sides allow equal labels, plus position-table entries authorizing all pairs or equal-copy pairs.",
    "why": "In both constructions, collapsing index names is a retraction and retaining names gives an induced subgraph. As an index grows, neither cop number nor maximum induced-path order decreases. This allows threshold comparisons, although the residue and position tables are expensive to search.",
    "compute": "Require connectivity. Record fixed positions and equality partitions separately for each index. Cap each index size at six: the path uses six vertices and a staged game transition only five. For each fixed table and fixed other index, find the first size g where three cops lose and the first size p admitting P6, using infinity for a missing threshold.",
    "progress_signal": "A finite g < p gives an explicit parameter to certify. Equality of thresholds is a near miss, not evidence that the larger graph is path-free."
  },
  {
    "idea": "Test coupled rings of private gates last. Vertices are (i,a,b), with i modulo k and distinct labels a,b in [m], m ≥ 4. Within each row a join consecutive layers. Across rows choose cyclic-distance masks for reversed pairs, equal second entries, exactly one cross-equality, and disjoint label pairs.",
    "why": "The construction exhibits a legal local escape from a consecutive cop path, but unlike the four-cop seeds it has no global evasion guarantee. The four masks also create many opportunities for a path to cross rows.",
    "compute": "Start at k=6 with at least one nonempty cross-row mask. Enumerate induced prefixes Q of order k−3, then an endpoint extension x and an edge yz outside N[Q] with xy present and xz absent. These are exactly the completed induced paths Qxyz. Label equality types cap m at 2k for this test and the staged game.",
    "progress_signal": "An exhaustive empty extension table certifies path-freeness. Retain a parameter only if the robber can also evade from every initial cop placement, not merely from the consecutive placement that motivated the gates."
  }
]
