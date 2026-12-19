{
  "action": "deepen",
  "reason": "Slack 8 admits a finite exact search without enumerating all maximal cliques. Any clique containing a degree-four type is contained in a single product; only the degree-three residual graph can yield a counterexample.",
  "hypothesis": {
    "idea": "Search the slack-8 residual graph, prioritizing the split transitions near 2q=3p and q=4p.",
    "why": "When u+c=4, a self-compatibility witness cut must have k≥2u and 8−k≥2c. Thus k=2u and W=[2u]. Against another type (v,V,d), this anchor has D=|V∩[2u]|. Compatibility says precisely |V∩[2u]|≥u+v and |V∖[2u]|≤c−d, so every neighbor belongs to split u's product. After deleting all five anchors, the total residual weight is at most 256L(p+q,3) by Vandermonde. For p≤q and q≥8193 this is at most 256L(2q,3)<L(q+8,4)≤M.",
    "compute": "For 1≤p≤q≤8192, use exact weighted-clique bounds on the residual graph. Prune parameter rectangles whenever a clique upper bound at the upper corner is at most the best product M at the lower corner; both weights and M are monotone. For any winning clique, list its types, verify every D inequality including self-pairs, and report its exact weight against the maximum over all five splits."
  }
}
