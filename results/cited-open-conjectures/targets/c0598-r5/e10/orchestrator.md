{
  "action": "deepen",
  "reason": "Test the 2+3 shore split before 1+4. On a spanning K₂,₃, any three occupied vertices of Q can move to any other triple in one turn, by Hall’s theorem. This lets the cops choose both vacancies after seeing the robber, without keeping an anchor fixed.",
  "hypothesis": {
    "idea": "Every connected P₆-free graph with a dominating 2+3 biclique has cop number at most three.",
    "why": "Open on the three-vertex shore B. A safe robber sees a nonempty subset of the opposite shore and no vertex of B. For each of the three pairs U⊂B, the cops can move to Q∖U. A winning robber must have a winning neighbor whose nonempty contact set in Q lies in U. Since the three pairs have empty intersection, at least two distinct replies are forced.",
    "compute": "Enumerate Q’s internal shore edges and one private exterior neighbor per q: deleting q leaves a four-vertex biclique, which cannot dominate in a counterexample by the previous elimination. Enumerate P₆-free seed completions up to shore symmetry. Branch on the three replies from the same opening state, allowing reuse of named vertices; then use all triple switches and moves off Q to prune. Treat cutoffs as unresolved. Promote only an explicit graph with exact induced-P₆ exclusion and unrestricted three-cop evasion from every opening."
  }
}
