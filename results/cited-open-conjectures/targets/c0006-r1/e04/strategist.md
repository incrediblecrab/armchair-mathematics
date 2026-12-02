[
  {
    "idea": "An upward counterexample at (5,7) may come from joining two differently oriented pieces of the logged (5,6) witness on 27=C vertices.",
    "why": "Take 13 consecutive witness vertices on the left and 14 on the right, as separate copies. Either piece can be reversed: a reflected AP7 contains an ordinary AP6 after deleting its first traversal vertex. Thus both halves are valid before joining them. Every red monotone cycle crossing the cut uses exactly two cross edges.",
    "compute": "Start with the first 13 and last 14 witness vertices. Try all four orientations, then shift the windows. Leave all 182 cross edges free. For each pair of internal increasing red paths whose vertex counts sum to five, including singleton paths, forbid the bridge and closing edge from both being red. Add blue-path clauses lazily from actual low-first AP7 tuples.",
    "progress_signal": "A satisfying join gives a 351-bit colouring. Verify zero red cycles on all 80,730 five-tuples and zero blue paths on all 888,030 seven-tuples. UNSAT excludes only the specified join."
  },
  {
    "idea": "An upward counterexample at (3,14) may be encoded by a 33-letter word over {0,1,2}: for i<j, colour ij red exactly when w[j]−w[i]=1 modulo 3.",
    "why": "Two successive red steps have increment 2, so their closing edge cannot be red. Unlike a symmetric five-cycle blow-up, the same two labels can give either edge colour depending on their order. The balanced word (012)^11 already has maximum blue clique 12, below the forbidden 14; the remaining obstacle is the path, not the clique.",
    "compute": "Search balanced words first, fixing w[1]=0 by label rotation but imposing no positional period. At every cut and for each x modulo 3, cap the number of prefix letters x+1 plus suffix letters x at 13: those vertices form a blue clique. Encode blue AP14 avoidance by shrinking intervals, starting low-to-high and then alternately moving the low endpoint right and the high endpoint left.",
    "progress_signal": "Publish any word whose independently computed maximum low-first blue AP order is at most 13. The modular triangle certificate then gives an avoider on 33=C vertices. A clique bound alone is not a hit."
  },
  {
    "idea": "Test for a downward failure at (4,9): the constraints on opposite vertices of red four-cycles may already force a blue AP9 on 27=C−1 vertices.",
    "why": "A pair is opposite in a red MC4 exactly when it has a common red neighbour on each of its two open cyclic arcs. There is also degree pressure: in cyclic order starting after v, its red neighbourhood has no increasing red three-vertex path. Its two possible path-ending heights therefore partition it into blue cliques of size at most eight. Every vertex must have blue degree at least 26−16=10.",
    "compute": "Leave all 351 edge colours free. For each pair introduce one bit choosing an arc on which common red neighbours are forbidden; impose that choice conditionally at every third vertex. Add the blue minimum-degree cuts and an interval encoding forbidding low-first AP9 in the original linear order. Do not rotate or reflect the blue-path constraint.",
    "progress_signal": "An independently checked unrestricted UNSAT proof gives R_ord(MC4,AP9)≤27<28. A verified model instead establishes the conjectured lower bound for this pair and rules out downward failure there."
  }
]
