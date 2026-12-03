[
  {
    "idea": "Downward at (3,12): test whether two disjoint blue cliques forced by a single red edge make an avoider on 27 vertices impossible.",
    "why": "The log's bounds give at least 136 red edges and maximum red degree 11. The average of d(u)+d(v) over red edges is Σd(v)²/e ≥ 4e/27 > 20. Thus some red edge has endpoint degrees (11,11) or (11,10). Its two red neighborhoods are disjoint blue cliques, leaving only five or six vertices outside. This covers every avoider without assuming pentagon structure or red maximality.",
    "compute": "Run one SAT instance per degree pair. Encode the two neighborhoods and their anchors with variable positions in the linear order; do not fix which anchor comes first. Forbid red triangles. Encode blue paths by interval DP: a path starting i,j with i<j continues as j,h for i<h<j, and one starting j,i continues as i,h. Forbid length 12 only in the smaller-endpoint-first orientation. Request and independently check UNSAT proofs.",
    "progress_signal": "Two checked UNSAT proofs certify R ≤ 27 < 28. Conversely, a model whose edge mask independently gives zero red triangles and zero blue AP₁₂ rules out this downward hypothesis. One exhausted degree pair alone is not a refutation."
  },
  {
    "idea": "Upward at (3,33): order ten copies of each vertex of the Wagner graph on 80 vertices, exactly the conjectured threshold.",
    "why": "On types modulo 8, make differences ±1 and 4 red and everything else blue. This gives zero red triangles, 1,200 red edges against a required minimum of 1,176, and largest blue clique 30. A pentagon blow-up on 80 vertices has a blue clique of at least 32, so this tests a genuinely different red graph with more room below the forbidden path length.",
    "compute": "Permute the eight types into four successive ordered pairs (a,b). For each pair independently choose h in {1,2,5,10} and emit (a^h b^h) repeated 10/h times. Rotations and reflections of the type labels leave just 645,120 words. Compute the longest smaller-endpoint-first blue alternating path per word in O(80²), maintaining row and column maxima for the two interval-DP orientations.",
    "progress_signal": "A word with maximum at most 32 is an explicit counterexample: publish the four pairs, their four h values, and the independently recomputed maximum. If every maximum is at least 33, the exact minimum retires this order family, not the Wagner graph."
  },
  {
    "idea": "Upward at (4,8): splice two independently chosen ordered halves on 25 vertices, solving the entire crossing-edge matrix rather than extending a seed by one vertex.",
    "why": "A monotone cycle meeting both sides of a cut uses exactly two crossing edges: the consecutive step across the cut and the closing edge. Once both interiors are fixed, every red MC₄ obstruction is therefore a binary clause on the interface. Table 9 already gives R ≥ 25, so a successful splice is decisive.",
    "compute": "Take each of the nine length-12 windows and each of the eight length-13 windows of the logged 20-vertex (4,7) mask as left and right interiors, giving 72 joins. Leave all 156 crossing edges free. Add the binary red-cycle clauses, red degree ≤ 14 and total red edges ≥ 171. For each surviving model, find a blue AP₈ and add the clause requiring at least one of its crossing edges to be red; neither fixed half can contain AP₈ itself.",
    "progress_signal": "A completed join is certified by its 25-vertex mask and zero hits on all 12,650 four-tuples and 1,081,575 eight-tuples. If all 72 joins are UNSAT, that excludes precisely these window pairs, not all 25-vertex colourings."
  }
]
