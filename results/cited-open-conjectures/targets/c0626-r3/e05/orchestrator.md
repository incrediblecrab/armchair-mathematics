{
  "action": "synth",
  "reason": "The antipodal search fixed the labels. For each remaining table, we can instead test all additive labelings at once. Start with the ten-full-cell tables that failed the sufficient margin test, up to row and column permutations.",
  "hypothesis": {
    "idea": "An 85-term table in C₉⁵ may miss length 45 for a non-antipodal labeling. For each feasible 45-selection, record its first three row margins and first five column margins modulo 9. Let R be the set of these eight-coordinate profiles. Seek a free rank-three direct summand K of (Z/9)⁸ disjoint from R.",
    "why": "Both omitted margins are determined modulo 9 because 45 is divisible by 9. Every additive labeling therefore gives a linear map A:(Z/9)⁸→C₉⁵ on profiles, and every such map is realizable by labels. Omission is exactly ker(A)∩R=∅. By Smith normal form every such kernel contains a free rank-three direct summand, so restricting to quotient maps with kernel K loses no counterexamples.",
    "compute": "Use the integral-flow cut test first on profiles divisible by 3. Reject the table if 0 is feasible. Enumerate three-spaces V in F₃⁸, pruning whenever 3V meets R: every lift K of V contains 3V. Only for surviving V test lifts, parameterized after a basis choice by 5×3 ternary matrices H. Each feasible profile reducing to nonzero v in V forbids one value of H(v) in F₃⁸/V. If a lift survives, output the table and quotient labels and verify the indexed count F(45,0)=0 at length 85. If the ten-full-cell orbits close, apply the same filter to unresolved 13-cell supports."
  }
}
