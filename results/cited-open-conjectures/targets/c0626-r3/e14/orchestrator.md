{
  "action": "deepen",
  "reason": "The reported exclusions favor the conjecture but do not settle it. One untested thirteen-block profile is especially tractable: its last six terms form three pairs, so their total and the sum of one term from each pair are both determined by a single group element.",
  "hypothesis": {
    "idea": "Test G=C₉⁵ at k=5 for a sequence P·a²b²c², where P has nine blocks of eight copies and one block of seven. Since D(G)=41, this sequence has exactly the required length 85; a miss at 45 would refute the conjecture.",
    "why": "Let A_j be the set of exact j-term sums of P and put s=a+b+c. A miss requires 0∉A₄₅, −s∉A₄₂ and −2s∉A₃₉: take respectively none of the six extras, one from each pair, or all six. If no s survives, the core is excluded for every choice of a,b,c.",
    "compute": "Start with ten-label cores surviving the ternary 15-sum and disjoint-3-sum filters. For each lifted core and surviving s, restrict each extra label x by −x∉A₄₄ and −2x∉A₄₃. Enumerate admissible a,b and set c=s−a−b. Test all 27 usages i,j,h∈{0,1,2} for −ia−jb−hc∈A_(45−i−j−h). If all fail, record the explicit labels and verify the exact indexed count F(45,0)=0 by occurrence-wise DP. A core coverage hole alone is not a counterexample."
  }
}
