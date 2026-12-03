[
  {
    "idea": "At (8,4), a K24 counterexample may be obtainable by deleting three vertices from the logged K27 witness after changing its circular cut.",
    "why": "A blue monotone C4 uses the four boundary edges of its vertices in circular order. Rotation and deletion therefore preserve its absence. Rotation can change the red alternating paths, so the 27 cuts give distinct opportunities without recoloring any edge.",
    "compute": "For each cut, list the eight-vertex sets supporting a red path in either rank orientation. Test whether three vertices hit every listed set: branch on the eight vertices of any unhit set, to depth three. If successful, delete the hitting set, pad to three deletions if necessary, and relabel in the resulting linear order.",
    "progress_signal": "A cut and three deleted labels specify the entire candidate. Verify zero red copies in each orientation over the 735471 eight-subsets and zero blue cycles over the 10626 four-subsets. Since T=24, this proves R≥25. Failure at all cuts excludes only these rotated induced subcolorings."
  },
  {
    "idea": "At (7,4), thin the blue graph of a Table 10 clique-avoidance witness rather than extending a Table 8 cycle-avoidance witness.",
    "why": "Table 10 gives R_ref(P7_alt,K4)≥22, so a coloring already exists on the target T=21 with neither red path orientation and no blue K4. The question is whether its blue monotone four-cycles can all be broken without completing a red path.",
    "compute": "Read the labeled K21 witness from [12], or regenerate it with `palt 7 k 4 ref 21`. Use one deletion bit per blue edge lying on an original blue monotone C4. Each such cycle must lose an edge; each oriented path on each seven-subset must retain at least one of its original blue edges. Solve these clauses exactly. Deletions outside the original cycles are unnecessary because they cannot break a cycle and can only create red paths.",
    "progress_signal": "A path with just one original blue edge certifies that edge cannot be deleted; a cycle with all four edges so protected immediately rules out that seed. A satisfying deletion mask gives a K21 candidate: independently check both red counts on 116280 seven-subsets and the blue count on 5985 four-subsets. Three zeros prove R≥22."
  },
  {
    "idea": "At (10,3), search for a K22 witness encoded by a ternary word with at most seven constant runs.",
    "why": "For i<j, color ij blue exactly when w[j]−w[i]=1 modulo 3. Two consecutive blue steps advance by 2, so their endpoints cannot close a blue triangle. The five-run pattern 0,1,2,0,1 already gives a blue C5 between runs; changing the run pattern changes the graph itself, not just the ordering of the fixed distance graph in the log.",
    "compute": "Fix the first symbol to 0 by label translation. Enumerate the run boundaries and either possible next symbol at each boundary: fewer than 4.3 million words in total. Discard any word with ten occurrences of one symbol, since these form a red clique. For each survivor compute the longest red alternating path by interval DP, keeping separate states for starting at the left and right endpoints and moving strictly inward.",
    "progress_signal": "A maximum of at most 9 across both starting sides is the success threshold. Publish the word and independently check zero red copies in each orientation over all 646646 ten-subsets and zero blue triangles over all 1540 triples. Since T=22, that proves R≥23; a minimum of 10 or more excludes only the seven-run family."
  }
]
