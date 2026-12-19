[
  {
    "idea": "At (8,4), delete three vertices from the 27-vertex seed and change where its cyclic order is cut.",
    "why": "Rotating the order preserves every blue four-set’s perimeter, but it can change which eight-sets contain a red reflective path. A deletion triple that fails in the published order can therefore succeed at another cut. The insertion obstruction does not cover this operation.",
    "compute": "For each of the 27 cuts, scan the eight-sets and record the mask of each set supporting either red rank sequence 07162534 or 70615243. Test all 2,925 deletion triples against these masks: a triple works exactly when it intersects every mask at that cut. For a hit, output the cut, the three original vertex labels, and the resulting K_24 masks.",
    "progress_signal": "Report the minimum number of surviving bad eight-sets over all cut/triple pairs. Zero is a counterexample after independently checking both red orientations on all 735,471 eight-sets and the blue perimeter on all 10,626 four-sets. A positive minimum rules out this entire family."
  },
  {
    "idea": "At (4,10), look for a K_28 whose longest increasing blue path has exactly ten vertices, with interleaved path levels.",
    "why": "Rank each vertex by the longest increasing blue path ending there. Equal ranks form a red clique, so each rank holds at most three vertices and at least ten ranks are necessary. At height ten, a blue ten-perimeter must visit every rank in order and close from rank 1 to rank 10. Thus most edge colors can be fixed without losing a solution.",
    "compute": "Test two explicit batches of rank words. First give ranks 1 and 10 size two and all others size three; independently interleave ranks 1/2 and 9/10 in otherwise sorted order (100 words). Then give rank 5 size one and all others size three; interleave 2/3 and 7/8 (400 words). For each word, force non-increasing-rank edges red. Force increasing edges that skip a rank blue, except 1-to-10 edges: none of the forced-blue edges can belong to a ten-perimeter. SAT now needs at most 90 edge variables, clauses for both red P_4 orientations, and blue clauses only for increasing ten-rank transversals.",
    "progress_signal": "A satisfying word and its free-edge bits reconstruct the full coloring. Verify zero red copies in both orientations and zero blue ten-perimeters directly on K_28. Checked UNSAT for all 500 words excludes these layouts, not other height-ten colorings."
  },
  {
    "idea": "At (10,3), search reflection-symmetric K_22 colorings whose eleven antipodal edges are blue, using a signed graph on eleven pairs.",
    "why": "Between two antipodal pairs, triangle avoidance and reflection symmetry permit exactly three blue patterns: no edges, the parallel matching, or the crossed matching. This leaves 55 ternary choices without fixing a Wagner graph or a fiber order. A triangle on three pairs lifts to a blue triangle exactly when its matching signs XOR to zero.",
    "compute": "Index pairs as (i,21-i), with parallel sign 0 and crossed sign 1. Forbid XOR zero on every present quotient triangle. With m present quotient edges there are 11+2m blue edges; eight red-edge peels give at least 91, while blue degree at most nine gives m≤44. Target m=40,41,42 in separate runs. Require indices 0,3,6,9 in that order to form a chordless quotient square with sign XOR one: its lift plus an antipodal edge supplies a blue five-cycle, avoiding the bipartite case that would force a red K_11. Add clauses for red P_10 copies as they are found.",
    "progress_signal": "Output the signed quotient for any survivor. Its expansion is an exact counterexample if all 1,540 triples are blue-triangle-free and neither red orientation occurs on any of the 646,646 ten-sets. An UNSAT result applies only to its anchored edge-count slice."
  }
]
