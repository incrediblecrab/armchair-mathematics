{
  "action": "deepen",
  "reason": "Order 24 is the first unresolved order. The order-22 census found an obstruction outside the dominant FFqbG family, so a complete census can reveal a mechanism that another gadget search would miss.",
  "hypothesis": {
    "idea": "A 24-vertex cubic graph with no FFqbG subgraph admits an unrestricted colouring but rejects four colours.",
    "why": "The dominant obstruction is cheap to exclude exactly: FFqbG has only one unused incidence, so any copy in a larger cubic graph is a seven-vertex component on one side of a bridge. No bridgeless graph needs that subgraph test.",
    "compute": "Shard the 117,940,535 connected simple cubic graphs of order 24. Skip certified FFqbG copies and test four colours on every survivor. For each four-colour rejection, decide unrestricted feasibility by selecting an equal neighbour pair at every vertex, contracting the pairs, and checking that no required inequality becomes a loop. On a hit, publish graph6, a colouring checked on every edge and open neighbourhood, and a checkable UNSAT proof for the direct four-colour CNF forbidding monochromatic and rainbow neighbourhoods. If there is no hit, reconcile the shard counts to certify a lower bound of 26 vertices."
  }
}
