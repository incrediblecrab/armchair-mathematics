[
  {
    "idea": "At (8,4), try inflating the certified (7,4) coloring on 20 vertices to 24 vertices without creating a red alternating path of order 8.",
    "why": "Replace each vertex by a nonempty consecutive red clique and copy its original colors between cliques. A blue monotone four-cycle would have to use four distinct cliques, so it would project to a forbidden cycle in the seed. The only question is where four extra vertices can be placed without lengthening a red path too much.",
    "compute": "Use the logged K20 mask. Enumerate all 8,855 nonnegative vectors (e_0,...,e_19) summing to four, with clique sizes 1+e_i. For each coloring, compute the longest red path by starting at every directed red edge i→j and extending to j→k only when k lies strictly between i and j. Starting in both directions tests both reflections.",
    "progress_signal": "A maximum of at most 7 gives an explicit counterexample on K24: publish the vector and independently check both red orientations on all 735,471 eight-subsets and the blue perimeter on all 10,626 four-subsets. Otherwise the minimum maximum over the 8,855 vectors rules out this entire inflation family."
  },
  {
    "idea": "At (4,9), test a period-three coloring on K25 in which an edge i<j depends only on its gap j−i and on i modulo 3.",
    "why": "The unique blue cycle in the logged seed visits exactly the multiples of three. This family can recolor its gap-three edges together and compensate throughout the interior, unlike the excluded endpoint repairs. It does not impose wraparound symmetry: the closing edge of gap 24 remains independently selectable.",
    "compute": "Use one Boolean variable for each realizable (gap, residue), just 69 in total. Add the two red-path prohibitions for each four-subset and the blue-perimeter prohibition for each nine-subset, deduplicating clauses. For extra pruning, each ordered pair of endpoint residues permits at most two distinct red gaps: three such gaps in decreasing order can be nested, alternately retaining the right and left endpoint, to realize a red four-vertex path.",
    "progress_signal": "A satisfying 69-bit mask is a candidate with no unspecified edges. Expand it and count forbidden copies directly on all 12,650 four-subsets and 2,042,975 nine-subsets; zero in both checks refutes the formula. A checked UNSAT proof excludes period three, not arbitrary interior repairs."
  },
  {
    "idea": "At (11,3), look for two interleaved red ten-cliques A and B whose cross-edge colors are determined by their blue neighborhoods in the five remaining vertices T.",
    "why": "Every K25 witness must contain two such disjoint cliques. The inward-edge loss bound gives at least 300−(24+23+⋯+16)=120 blue edges. Blue degrees are at most 10 because every blue neighborhood is a red clique. Thus at least 15 vertices have degree 10; two must be blue-adjacent or those 15 form a red clique. The neighborhoods of that adjacent pair are disjoint red ten-cliques, leaving exactly five vertices.",
    "compute": "Test three orders of five-vertex runs: ABTAB, ABATB, and TABAB. Keep all 100 incidences from A∪B to T and all 10 edges inside T individually variable. Set xy, for x in A and y in B, blue exactly when x and y have no common blue neighbor in T. This completion is safe: any triangle using xy must have its third vertex in T, and adding blue edges cannot create a red path. Require a vertex on each side with no blue neighbor in T to realize the degree-10 anchor. Forbid blue triangles and use inward-interval DP constraints for both red orientations.",
    "progress_signal": "A model gives the full K25 coloring from 110 bits and its run order. Verify zero blue triangles on 2,300 triples and zero red paths in either orientation on 4,457,400 eleven-subsets; that would give R≥26 rather than 25. Checked UNSAT results exclude only the specified layouts, not the forced two-clique structure."
  }
]
