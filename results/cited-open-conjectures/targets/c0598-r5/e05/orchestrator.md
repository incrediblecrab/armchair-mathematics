{
  "action": "deepen",
  "reason": "The folded 6-cube gives a 32-vertex starting point where three cops provably lose. It has induced P₆s; the question is whether adding edge directions can destroy every P₆ while preserving evasion. Translation symmetry makes the unrestricted game cheap to test.",
  "hypothesis": {
    "idea": "Some Cayley graph on F₂⁵ is P₆-free and requires four cops. Prioritize connection sets containing S₀={e₁,…,e₅,e₁+⋯+e₅}, the folded 6-cube generators.",
    "why": "For S₀, three closed neighborhoods cover at most 21 of 32 vertices, so the robber starts safe. If no cop moves next to the robber, pass. Otherwise an adjacent cop covers only one of the six exits by triangle-freeness; each other cop covers at most two because distinct vertices have at most two common neighbors. An exit remains. This proves evasion for the starting graph without assuming it survives added edges.",
    "compute": "Enumerate supersets of S₀ modulo permutations of its six generators, then remaining full-rank connection sets up to change of basis. Reject graphs with an induced P₆ or a dominating triple. For each survivor translate the robber to 0 and initialize all unordered cop triples outside S∪{0}, allowing repeats. Retain C iff every legal cop move to D admits t∈S∪{0} with D+t retained. At the fixed point verify every opening has a retained translate. For a hit, report S, the exact induced-P₆ count, and fixed-point counts with opening coverage."
  }
}
