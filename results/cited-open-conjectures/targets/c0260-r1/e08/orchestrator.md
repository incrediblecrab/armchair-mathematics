{
  "action": "deepen",
  "reason": "The oddness-two argument proves pairwise compatibility. Four odd cycles are the first case where that need not suffice. Their gap conflicts can be tested directly without enumerating cubic graphs.",
  "hypothesis": {
    "idea": "Every minimum 2-factor with exactly four odd cycles and a four-colored matching contraction admits simultaneous gap choices on all four cycles.",
    "why": "Record the matching colors as a cyclic word on each odd cycle. Two gap choices on different cycles conflict only if they use the same induced color and a matching edge pairs their endpoints. One chosen gap therefore blocks at most four choices on another cycle: two endpoints, each paired to a vertex incident with two gaps. A cycle with more than 4(r−1) choices can be set aside and colored last when r cycles remain.",
    "compute": "Search for a failing profile in increasing total odd-cycle length, using 70 as a search budget rather than an established cutoff. Encode four odd cyclic words with unequal adjacent letters and a partial pairing of equal-letter vertices across cycles. Forbid alternating squares between odd cycles, since switching one lowers oddness. Enumerate each gap with each color missing from its four-letter window, apply the deletion bound, and test for a compatible transversal. If a failing profile appears, try to realize it in a simple cubic graph and test unrestricted (1²,2⁴)-colorability. Only an explicit graph with an independently checked unrestricted UNSAT certificate counts as a counterexample."
  }
}
