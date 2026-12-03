{
  "action": "deepen",
  "reason": "The realized-array catalog is still an untested source of exact certificates. Each entry also gives explicit distance-j graphs whose second eigenvalue and distance ordering can differ from the original graph’s.",
  "hypothesis": {
    "idea": "An untested sporadic graph, or one of its connected distance-j graphs, has an eligible interior score strictly above both endpoint scores.",
    "why": "One realized intersection array suffices to test all these graphs without enumerating vertices. The original graph is the j=1 case, so the search also closes the catalog gap identified in earlier rounds.",
    "compute": "Screen catalogued realized arrays of diameter at least 5, starting with the Foster and Ivanov–Ivanov–Faradžev graphs. For each j, use B_j=v_j(B_1) on the original distance layers. Compute breadth-first layers from layer 0 in its support; discard disconnected cases, and retain a merged layer only if its neighbor counts into each breadth-first layer are constant. For each resulting distance-regular graph of diameter D≥5, recompute its own second-largest distinct eigenvalue and cosines. Test i²(1−u_e)−e²(1−u_i)>0 for both e=D−1,D at the same D/2<i<D−1, using exact algebraic signs. Report any hit by source graph and j; otherwise record the arrays actually screened."
  }
}
