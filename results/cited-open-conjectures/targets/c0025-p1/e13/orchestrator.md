{
  "action": "team",
  "reason": "The bound is attained, but the reconstructed scan does not identify which maximal actions remain untested. Two independent exact computations can close that gap; a third can replace the isolated alternating-group tests with an exhaustive finite range.",
  "hypothesis": {
    "idea": "Test maximal actions missing from the named census, prioritizing sporadic and small-field simple groups. Independently test every maximal action of A_n for 5 ≤ n ≤ 50.",
    "why": "Every proper stabilizer lies in a maximal one, and enlarging it can only decrease δ. The alternating range includes A₈/AGL(3,2), where δ = 13/45, so it covers a known near-extremal action as a cross-check.",
    "compute": "1. Use official CTblLib maximal-subgroup fusions and stored coset characters. Record (G,H,index), not just G or the index; distinguish unavailable data from an exclusion. 2. Independently evaluate ATLAS class-representative words on matching standard generators in available primitive permutation representations. Mark exactly the classes with no fixed point. 3. For A_n, use subset sums of cycle lengths for intransitive stabilizers, wreath-product cycle types for imprimitive stabilizers, and the primitive-group library for proper primitive subgroups. Counting both halves of a split class as covered gives a safe exclusion bound; resolve them by conjugator parity whenever that bound is inconclusive. For any apparent violation, report the explicit action, every missing class, and the exact sum of their reciprocal centralizer orders."
  }
}
