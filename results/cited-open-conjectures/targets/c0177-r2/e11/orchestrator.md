{
  "action": "deepen",
  "reason": "The sharp cap leaves only 20 of the 108 Petersen-core colourings. Search directly for a larger cap that eliminates all 108, rather than enumerating larger cubic graphs and cutting them afterward.",
  "hypothesis": {
    "idea": "A connected 18-vertex cap with four labelled degree-two ports and all other vertices cubic may block every extension when joined to Q by four matching seams.",
    "why": "The earlier census stopped at cap order 16. The 108 core colourings give an exact target for an inverse search: each successful extension identifies a specific colouring that the next cap must invalidate.",
    "compute": "Encode the cap edges, degrees, simplicity and connectivity in SAT, fixing Q and its four seams. For each candidate, test extensions of the 108 states using distances in the intact join. For every full colouring found, add a clause requiring some same-colour pair to have a path of length at most its colour radius in the next join; encode path predicates exactly so the clause excludes no counterexample. Reuse clauses across candidates. If no state extends, output the cap edge list and independently certify failure by enumerating every eligible B and maximal disjoint A and giving a residual odd cycle for each. If synthesis proves UNSAT, report only the exclusion at order 18; a timeout is inconclusive."
  }
}
