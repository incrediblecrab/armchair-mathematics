{
  "action": "deepen",
  "reason": "Reopen (4,8) with a stronger constraint: the reported edge bound uses one peeling order, but all 64 choices of peeling from the outer or inner end of AP₈ must be nearly tight on the same colouring. At 129 blue edges, every choice must be exactly tight.",
  "hypothesis": {
    "idea": "Use simultaneous peel constraints to settle the three remaining blue-edge totals on 25 vertices, starting with m=129, where no peel can miss an eligible row or column.",
    "why": "Run six peels. Outer peels alternate smallest row per column and largest column per row; inner peels alternate smallest column per row and largest row per column. Each alternation starts with its first listed operation and advances only when that end is chosen. A surviving edge reconstructs AP₈ by undoing the peels: an outer peel restores a vertex beyond the current extremes, and an inner peel restores one strictly between the endpoints of the current innermost edge. Each peel raises the minimum row, lowers the maximum column, or raises the minimum edge span by one. Thus the six capacities are 24,23,22,21,20,19 in every schedule, and the total unused capacity in each is exactly 129−m.",
    "compute": "Validate reconstruction on small ordered graphs, then encode the schedules with shared prefixes alongside the existing unrestricted cycle and path constraints. Test m=129,128,127 with respective deficit budgets 0,1,2, fixing no witness edges. For any model, export the colouring and independently count red MC₄ on all 12,650 four-subsets and blue AP₈ on all 1,081,575 eight-subsets; two zero counts certify a counterexample. Otherwise report only proof-checked exclusions."
  }
}
