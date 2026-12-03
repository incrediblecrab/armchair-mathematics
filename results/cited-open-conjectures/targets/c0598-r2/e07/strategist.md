[
  {
    "idea": "For k=6, switch a cut in the odd graph KG(7,3). Its vertices are the 35 triples of [7], initially adjacent when disjoint. Choose a set U of triples and toggle adjacency across U and its complement only.",
    "why": "The starting graph has minimum degree four and girth at least five, so three cops lose. Switching can destroy an induced P6 without deleting any vertices. It can also help the cops, so the original lower bound must be retested.",
    "compute": "Enumerate cuts invariant under the label permutation (1 2 3). It has five fixed triples and ten orbits of size three; complementary cuts give the same graph, leaving exactly 16,384 masks. Reject disconnected graphs, dominating triples, and graphs with an induced P6. On survivors compute the greatest safe-state fixed point S: r in S(C) must lie outside N[C], and for every legal cop move C→D, N[r] must meet S(D). Include passes and repeated cop positions.",
    "progress_signal": "A hit is a cut mask with an exhaustive zero-P6 count and S(C) nonempty for every initial triple C. If no mask passes, this excludes the specified cuts, not arbitrary switches."
  },
  {
    "idea": "For k=6, join three induced Petersen graphs in a ring. Test whether interfaces between three-cop rooms can force a fourth cop without creating a six-vertex path.",
    "why": "Each room is already P6-free and needs three cops in isolation. Unlike substitution, the interface lets different vertices of the same room have different exits. The key question is whether outside cops can exploit those exits more effectively than the robber.",
    "compute": "In each room label vertices (i,s) by the pair {i−s,i+s} modulo 5, with s in {1,2}; join disjoint pairs internally. From room j to room j+1 modulo 3, include the undirected edge (i,s)(h,t) according to one bit indexed by (s,t,cyclic distance(i,h)). Reuse the 12-bit table on all three interfaces. Test all 4,096 tables twice: aligned, and with labels 0 and 1 transposed on the receiving side of the final interface only. Screen the 30-vertex graphs for connectivity, induced P6s and dominating triples, then solve the unrestricted three-cop game on survivors.",
    "progress_signal": "Separate tables that already create a P6 across two rooms from those that fail only around the ring. A counterexample requires the table and twist, zero induced P6s across the whole graph, and a closed evasion set covering every initial cop triple; resistance inside a room does not suffice."
  },
  {
    "idea": "For k=7, add chords to the flip graph on the 105 perfect matchings of K8. Two matchings are initially adjacent if their union contains an alternating 4-cycle and they agree elsewhere.",
    "why": "This starts with an explicit four-cop evasion margin. Every closed neighborhood has size 13, and distinct closed neighborhoods intersect in at most three vertices, as can be checked over all pairs. Four cops therefore cannot dominate initially or cover all 13 replies after moving from a safe state. Chords may eliminate P7s; the evasion margin can be measured again rather than assumed.",
    "compute": "Color labels 1–4 red and 5–8 blue. Classify each distinct nonadjacent pair of matchings by its alternating-cycle lengths, counting common edges as doubled: (6,2), (4,4), or (8). Split each class by whether the two matchings have equal numbers of red-blue edges. Test all 64 choices of classes to add. Run induced-P7 search first. For each survivor test initial domination and whether, for every r, no four closed neighborhoods centered away from r cover N[r]. If this sufficient test fails, solve the four-cop game using permutations preserving the color partition to reduce states.",
    "progress_signal": "A six-bit mask with zero induced P7s and both cover tests passed gives a directly checkable counterexample at k=7. A failed local cover test is not an exclusion: only an actual four-cop win rules out that P7-free mask."
  }
]
