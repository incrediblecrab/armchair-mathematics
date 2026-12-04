{
  "action": "synth",
  "reason": "The evidence favors equality. The second exchange inequality has a direct proof once the two repairs are ordered by chord deficit. That makes an end-to-end certificate more valuable than another candidate search.",
  "hypothesis": {
    "idea": "Combine the structural reductions and finite exclusions into a checkable proof, without assuming that either repair contains every allowable path chord.",
    "why": "Write δ_B=L+1−e(F−B) and swap A,B so δ_A≥δ_B. Let i vertices of Y=A∖B lie on the path repaired outside B. They induce at least Q(i)−δ_B edges. Charge edges at A∩B, edges outside A, and the degrees of these i vertices, subtracting their internal edges to avoid double counting. The remaining p−i vertices of Y contribute at most p(p−i) edges to B∖A and at most one further edge in F−B, the repair edge. Hence D≤(o−p)d+p²+L+2+(d−p)i−Q(i)+δ_B−δ_A. The last term is nonpositive, proving the ledger bound. The first bound follows by reserving the potential chords on the at least k−p path vertices outside A∪B.",
    "compute": "Regenerate the 125 scalar tuples and 459 cover shards from the stated inequalities rather than taking either list as input. For every large exchange distance, check Z<(p−T)(T+1): this forces a vertex of cross-degree >T, and its neighbors cannot all have degree ≤T without exceeding Z. Then check P>2r and the final small-distance contradiction row by row. Supply the generator and verifier, or identify the first case they do not certify; a proof hash alone does not establish exhaustive coverage."
  }
}
