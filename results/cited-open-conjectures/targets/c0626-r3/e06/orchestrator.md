{
  "action": "deepen",
  "reason": "The previous searches excluded particular labelings, not all additive labelings of a table. At D(C₉⁵)=41 and k=5, the remaining label choices can be tested exactly as a kernel-avoidance problem.",
  "hypothesis": {
    "idea": "Test the 85-term capacity table with rows (8,8,8,0,0,0), (8,8,8,0,0,0), (8,0,0,8,0,5), (0,8,0,0,8,0). Seek row and column labels in C₉⁵ whose cellwise sums avoid a 45-term zero-sum.",
    "why": "No 45-term selection has all margins divisible by nine. Such a selection must use zero copies on every bridge of the support graph, since each capacity is below nine. That leaves the 2×3 core, where each column can contribute at most nine terms with divisible margin, hence at most 27 in total. So a hit must depend on the labeling.",
    "compute": "Let M⊂(Z/9)^8 be the feasible 45-term margin residues, dropping the last row and column since both totals are 45. An avoiding labeling exists exactly when M misses a rank-three direct summand: every label map to C₉⁵ has such a summand in its kernel by Smith normal form, and conversely one can quotient by it. First enumerate the 3-planes U⊂F₃⁸ disjoint from {v:3v∈M}. For each survivor choose lifted coordinates (a,b) adapted to U. Its summand lifts are the graphs b=3H(a mod 3), with H a 5×3 ternary matrix. Each feasible margin with b divisible by three forbids H(a mod 3)=b/3 mod 3. Solve these constraints; for any surviving H, extract the quotient labels and independently certify N₄₅=0 by indexed subsequence DP. If none survives, the table is excluded for every additive labeling."
  }
}
