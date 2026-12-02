{
  "action": "deepen",
  "reason": "Test cographic matroids with overlapping separators. Unlike the clique and modular-gluing tests, one computation here covers every bridgeless subgraph of a host, including asymmetric examples at no extra search depth.",
  "hypothesis": {
    "idea": "Search M*(G) for every bridgeless spanning subgraph G of K_{4,8}, including disconnected graphs and isolated vertices. The host has dual rank 21, so the search reaches gamma degree 10.",
    "why": "Right vertices can attach to different overlapping triples of the four left vertices. Varying their multiplicities changes which edge deletions create bridges, and hence changes dual flat chains. Yet a graph is encoded exactly, up to right-vertex permutation, by its neighborhood multiplicities.",
    "compute": "Represent G by counts a_A of right vertices with neighborhood A⊆{1,2,3,4}. A dual flat corresponds to deleting edges so the remaining graph G' is bridgeless. Enumerate transitions A→B⊆A with counts n_AB, weighting each by ∏_A(a_A!/∏_B n_AB!); discard destinations with bridges. Set ν(G)=|E|−|V|+c(G), counting isolates in c. Solve DH*=V once in increasing ν: the interval rank for G→G' is ν(G)−ν(G'), and the empty edge set has h=1. Test every resulting gamma polynomial by exact square-free Sturm count. For any deficit, output the neighborhood counts and independently recompute H* from the labeled flats and the paper’s reversed, sign-twisted characteristic kernel."
  }
}
