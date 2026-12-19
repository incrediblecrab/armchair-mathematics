{
  "action": "deepen",
  "reason": "For defect 4, one linear inequality suffices for real-rootedness. The large-final-block result already proves it without knowing the prefix. Test whether a bounded suffix of short blocks can do the same, which could settle every quartic row at every size.",
  "hypothesis": {
    "idea": "After inspecting a bounded number of terminal blocks, the pullback of L = 4g₁ − 16g₀ − g₂ is coefficientwise nonnegative on the prefix gamma coordinates.",
    "why": "L = −16G(−1/4). If g₀,g₂ > 0, then L ≥ 0 puts a real gamma zero on each side of −1/4, allowing equality and a double root. If either endpoint coefficient vanishes, real-rootedness already follows from gamma nonnegativity. Only total y,z-degree at most 10 is needed for either parity.",
    "compute": "First check L on the existing exact quartic rows. If it passes, pull L backward through unresolved short suffixes, pruning a suffix as soon as every coordinate is nonnegative for all admissible prefix sizes. Use parity-separated Newton differences in prefix size; when prepending an unbounded block, certify its multiplicity tail jointly rather than assuming the one-block cutoff survives composition. Evaluate branches reaching the empty prefix directly at F=x. A negative coordinate is not a counterexample. For any actual profile with L<0, compute g₁²−4g₀g₂: only a negative discriminant warrants reporting the profile, i, and exact row as a counterexample."
  }
}
