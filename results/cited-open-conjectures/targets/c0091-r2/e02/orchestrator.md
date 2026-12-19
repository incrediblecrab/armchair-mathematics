{
  "action": "deepen",
  "reason": "GP(7,2) already rejects four colours. Test whether deleting edges restores unrestricted feasibility before it restores four-colour feasibility. A gap on a partial graph can be turned into a cubic counterexample without losing the obstruction.",
  "hypothesis": {
    "idea": "Some connected subgraph of GP(7,2), or of another four-colour-rejected cubic graph, admits a proper colouring with exactly two neighbour colours at every degree-three vertex, but admits no such four-colouring.",
    "why": "Complete each missing incidence at a vertex x with a fresh K4 whose edge ab is subdivided by p, adding the edge xp. For any distinct colours on x and p, colour a and b with a third colour and the other two K4 vertices with the colours of x and p. This satisfies every cap vertex. At each deficient x the new port colours can always be chosen to bring its neighbourhood to exactly two colours. Conversely, every colouring of the completion restricts to a valid partial colouring.",
    "compute": "Search the edge-deletion lattice of GP(7,2) up to isomorphism, then repeat on four-colour-rejected seeds from a small cubic-graph census. Prune below every four-colourable node: deleting edges only relaxes the partial constraints. At each four-colour rejection, test with |V| labels, not just five. On a gap, retain a failing connected component, construct its cubic completion, and output the edge list, full colouring, and an independently checkable four-colour UNSAT certificate."
  }
}
