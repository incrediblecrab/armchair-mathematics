{
  "action": "swarm",
  "reason": "The bridge margin tends to zero, but neither tested family lets both sides of the cut vary independently. There is also a rigorous search filter: Cauchy–Schwarz gives m² ≤ R·Σ_{uv∈E}√(d_u d_v), and the Rayleigh bound at x_v=√d_v bounds that sum by mλ₁. Thus a counterexample must satisfy m < λ₁(λ₂+1).",
  "hypothesis": {
    "idea": "Search two cliques of independently varying sizes joined by a complete bipartite cut between selected subsets. In parallel, test cuts with two distinct cross-neighborhoods and investigate whether the stronger bound m ≥ λ₁(λ₂+1) holds.",
    "why": "Unequal clique sizes can compensate for an asymmetric cut. A second cross-neighborhood lets the cut raise degrees without forcing all its edges through the same vertices. The stronger bound, if proved, would settle the conjecture directly; its failure alone would not refute it.",
    "compute": "For each candidate compute R by edge type and the adjacency quotient by cell counts. To certify a failure, give explicit cell sizes and a rational t, prove R < t+1 by rational upper bounds on the radicals, and use an exact Sturm count to show the quotient has at least two eigenvalues above t. This certifies λ₂ > t without numerical eigenvalue ordering."
  }
}
