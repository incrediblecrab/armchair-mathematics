[
  {
    "idea": "Test whether a published lower-bound coloring extends by one vertex at (a,b)=(8,4) or (6,6). The target orders are 24 and 27, respectively.",
    "why": "For these even values of a, the reflective prediction is one below the ordered prediction. Table 8 supplies reflective-avoiding colorings exactly one vertex short of each target. Extending a fixed coloring is a 2-SAT problem, much smaller than searching for a coloring from scratch.",
    "compute": "Decode each published graph6 witness with edges blue and vertex order unchanged. Try every insertion position, using one Boolean variable per new edge. Enumerate forbidden copies containing the new vertex: both red path orientations and the blue monotone cycle. Discard copies already broken by an old edge. Each remaining copy gives a unit or binary clause because the new vertex has degree at most two in either pattern.",
    "progress_signal": "A satisfying assignment gives an explicit coloring at the conjectured Ramsey number. Publish its ordered edge list and independently count red identity paths, red reflected paths and blue cycles; the certificate is (0,0,0). UNSAT in every insertion position rules out extensions of that witness only."
  },
  {
    "idea": "At (a,b)=(9,3), fix a triangle-free blue graph on the target 20 vertices and search for a vertex order that suppresses both red path orientations.",
    "why": "On labels 0 through 19, color a pair blue exactly when its distance around the 20-cycle is at least 7. A blue triangle would have three cyclic gaps of at least 7 summing to 20, so none exists in any order. Only the red alternating path remains to be controlled.",
    "compute": "Enumerate all 184756 interleavings of (0,...,9) with (19,...,10), preserving each list's order. Repeat with the second list reversed and with the even and odd labels as the two lists. For each shuffle, compute the longest red alternating path by interval DP: start at a red edge and alternately replace its left or right endpoint by a strictly interior vertex along a red edge. Test both starting moves.",
    "progress_signal": "A maximum of at most 8 certifies a counterexample: publish the shuffle and verify both orientations on every 9-subset. If no shuffle works, report the exact minimum maximum; this excludes the tested orders, not all orders of the graph."
  },
  {
    "idea": "Test the opposite direction at (a,b)=(9,4): the true value could be 27 rather than the predicted 28.",
    "why": "The exact entries in Table 8 support the conjecture, but this entry gives only R≥27. A checked impossibility proof on 27 vertices would settle the pair without needing a larger coloring.",
    "compute": "On 27 vertices, forbid a blue boundary cycle on each increasing quadruple. Instead of listing red 9-subsets, give each red edge (i,j) two integer ranks in [2,8], one for each endpoint that can move next. For every red transition (i,j) to (k,j) or (i,k), with i<k<j, require the outer rank for that move to exceed the inner rank for the opposite move. This encoding is exact: the longest continuation lengths, counted in vertices, are feasible ranks precisely when both red orientations avoid order 9. Use unary ranks and a proof-producing SAT solver.",
    "progress_signal": "A checked UNSAT proof on 27 vertices plus the independently verified 26-vertex witness certifies R=27<28. A SAT model on 27 instead raises the lower bound to 28 and rules out this downward counterexample. A timeout establishes neither."
  }
]
