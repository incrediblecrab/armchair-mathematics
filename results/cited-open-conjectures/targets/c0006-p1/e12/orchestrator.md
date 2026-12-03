{
  "action": "deepen",
  "reason": "At (4,8), every 25-vertex avoider must contain a red triangle whose three vertices all have red degree 14. This gives a seed-independent branch with three constrained neighbourhoods rather than one.",
  "hypothesis": {
    "idea": "Decide whether a 25-vertex avoider exists by branching on the ordered ranks of a fully saturated red triangle.",
    "why": "The total red-degree deficit from 14 is at most 8, so at least 17 vertices are saturated. If they induced no red triangle, each would have at most 7 saturated red neighbours, since those neighbours would form a blue clique. That would require at least 17·7=119 red edges to unsaturated vertices, whose total degree is at most 8·13=104. Now fix a saturated red triangle. It sends 36 red edges to the 22 outsiders. None can meet all three anchors in red, since a red K4 contains MC₄. Hence at least 14 outsiders meet exactly two anchors in red. Each anchor pair accounts for at most 6 such outsiders: together with the third anchor they form a blue clique. Thus some pair accounts for at least 5.",
    "compute": "Branch over a<b<c without rotating or reflecting the order. For each anchor pair, forbid common red neighbours in the open cyclic arc not containing the third anchor: such a neighbour would complete a red MC₄ with the triangle. Impose the attachment counts above and, at each anchor, partition its 14 red neighbours in cyclic scan order into two blue 7-cliques by longest red path rank. Search with exact ordered MC₄ and standard AP₈ constraints. For a satisfying mask, count forbidden copies on all 12,650 four-subsets and 1,081,575 eight-subsets; zero for both proves R_ord(MC₄,AP₈)≥26 against the prediction 25. Checked UNSAT across all branches proves only the upper bound 25."
  }
}
