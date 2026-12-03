{
  "action": "deepen",
  "reason": "Two triangles sharing an edge can distinguish all four parts of a complete four-partite graph, even with unequal part sizes. Sharing the edge keeps the squared-norm test on six vertex draws, the same size as the successful clique-three audit.",
  "hypothesis": {
    "idea": "For an ordered triangle abc, assign x the vector e_i−1/4·1 in R⁴ if x misses exactly root i, and e₄−1/4·1 if it sees all three roots. Start vertices seeing at most one root at zero. Let K_abc be the Gram matrix and Y_ab its average over c in N(a)∩N(b). Test whether the average of ‖A+Y_ab‖²_F/n² over ordered edges ab, weighted by |N(a)∩N(b)|², is at most 9/16 when G is K₅-free and δ≥9/16.",
    "why": "Every Y_ab is PSD, so the proposed bound would imply (3) for r=4. On every complete four-partite graph, A+K_abc is exactly 3J/4 for every root triangle. Away from equality, K₅-freeness still guarantees that vertices assigned the fourth vector form an independent set.",
    "compute": "Expand the weighted excess on six draws a,b,c,d,x,y using the product (A_xy+K_abc(x,y))(A_xy+K_abd(x,y))−9/16, gated on abc and abd both being triangles. Keep collisions, including c=d. Screen the known witness obstructions and independently weighted KG(9,2) bags first. At any positive excess, compute the actual D before treating it as evidence against (3). If the zero assignment fails, fit permutation-equivariant vectors for the ambiguous masks; seek an exact six-vertex flag certificate only for a surviving kernel."
  }
}
