{
  "action": "deepen",
  "reason": "At s=15, an A₅ pencil action reduces the search to four factor seeds, with exactly 901 candidates for the first. The earlier A₆ exclusion does not rule out supports invariant under this smaller group.",
  "hypothesis": {
    "idea": "Label the 16 pencil vertices by u and the 15 double transpositions of A₅. Let A₅ fix u and act by conjugation. Search for an invariant support, without requiring an invariant signing.",
    "why": "The neighbor pairs at u form four orbits of sizes 15, 30, 30, 30. For a commuting pair {a,b}, its stabilizer V₄ fixes u,a,b,ab and acts regularly on each of three remaining four-vertex sets. The seed must contain the cycle u–a–ab–b–u. On the remaining vertices, each four-set has three invariant internal matchings and each pair of four-sets has four invariant cross matchings. Selecting matchings of total degree two at each four-set gives exactly 901 seeds.",
    "compute": "Expand each of the 901 seeds to its 15 factors. Reject repeated factors, intersections other than two edges, and inconsistent rectangle XOR equations. For each survivor, enumerate seeds for the three remaining neighbor-pair orbits, each fixed by its order-two stabilizer; apply the same checks after adding each orbit. Solve signs on individual flags, not flag orbits. Accept only an explicit 242×242 lift N with all row and column sums 16 and NNᵀ=15I+J−P for the mate involution P."
  }
}
