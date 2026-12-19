{
  "action": "deepen",
  "reason": "Search triangle-free complements without fixing k first. In this class, Tutte’s theorem reduces every indispensable edge to one of two witness shapes, so the search can enforce minimality before testing extendability.",
  "hypothesis": {
    "idea": "A nonuniform blow-up of a small nonbipartite triangle-free graph H could give a counterexample G = H̅. Use fiber sizes as integer variables and put r = ν−2k, with Δ(H) ≤ r−3.",
    "why": "Since α(G) ≤ 2, restoring a forced edge xy in a Tutte witness leaves at most two components after removing the barrier U. Thus |U| ≤ 1. If U is empty, the witness consists of two odd cliques of size at least three joined only by xy. If |U| = 1, the endpoint components must be singletons: their union after restoring xy is disjoint from a third component and hence must be a clique. Its r−3 vertices exhaust the H-neighborhoods of both endpoints. In particular, vertices in a repeated fiber can only use this second shape, so that fiber’s weighted H-degree must equal r−3.",
    "compute": "Enumerate connected, twin-free, nonbipartite triangle-free templates through ten vertices, with positive fiber sizes and ν ≤ 48. For every distinct nonadjacent template pair x,y, require even helper sets of size at least two each, totaling r−2, taken from N_H(y) and N_H(x) respectively and completely joined across in H. Impose the repeated-fiber degree equalities, r even, and 2 ≤ r ≤ ν/2. For survivors, test complementary matching positivity over all r-vertex fiber occupancies, not universal matchability. Certify any hit with explicit weights, k, and an exact forced-edge count triple for every edge type."
  }
}
