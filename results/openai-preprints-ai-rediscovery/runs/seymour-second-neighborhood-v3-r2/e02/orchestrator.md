{
  "action": "synth",
  "reason": "Combine arc deletion with weighted blow-ups. Minimizing the template rather than its blow-up gives a canonical weight vector for each vertex, so deletion constraints at different vertices can be coupled by a single matrix identity.",
  "direction": "P",
  "hypothesis": {
    "idea": "Choose a template admitting positive rational x with Mx>0, minimal first in order and then in arcs. Prove M is invertible with B=M⁻¹≥0. For every arc v→u, derive (1+e)B[u,v] ≥ 1+∑_{t∈D}B[t,v], where D consists of second neighbors of v reached only through u, and e indicates an alternate two-step path from v to u.",
    "why": "If Mh≥0 for rational h with a negative coordinate, move x along h until its first coordinate hits zero. Restricting to the remaining support can only remove second neighbors, yielding a smaller weighted counterexample. This gives inverse nonnegativity. Now column v of B gives margin exactly 1 at v and 0 elsewhere. If deleting v→u leaves positive margin at v on this column, adding a sufficiently small positive multiple of x makes every margin positive after deletion, contradicting arc minimality.",
    "compute": "Formalize these two reductions first. Then derive the simultaneous-deletion inequalities for every proper subset of each outgoing row and apply them also to the reversed template, whose inverse is Bᵀ. Seek an exact contradiction using MB=BM=I; do not assume the unweighted minimum-degree bound applies to the weighted template."
  }
}
