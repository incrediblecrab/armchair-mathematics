{
  "action": "deepen",
  "reason": "Order 13 is the first unresolved order for k=3. The restricted searches excluded only two role layouts; all 14 feasible degree profiles can be tested without assuming a host graph or symmetry.",
  "hypothesis": {
    "idea": "No order-13 realization of the 14 profiles admits compatible criticality witnesses for every heavy arc.",
    "why": "A heavy arc u→v that uniquely crosses X→Y with separator S must have |X|,|Y|≥2, since its tail has outdegree above 3 and its head has indegree above 3. Then N⁺(X\\{u})=S∪{u}: no arc from X\\{u} reaches Y, and fewer than three out-neighbors would separate that nonempty set from Y. Dually, N⁻(Y\\{v})=S∪{v}. These necessary conditions prune witnesses without assuming the order-12 cut-pair exclusions generalize.",
    "compute": "Enumerate heavy-forest orbits for all 14 profiles up to reversal, including isolates and preserving the identity of the two copies of any R vertex. For each orbit, solve jointly for adjacency and one sole-crossing cut per heavy arc, enforcing the neighborhood equalities. Add connectivity cuts from failed deletions until UNSAT or a candidate survives. For a candidate, output labeled adjacency, degree pairs, strong-connectivity results for all 92 deletions of at most two vertices, and an explicit sole-crossing cut for every arc. Claim an order exclusion only after checking orbit coverage and all UNSAT proofs."
  }
}
