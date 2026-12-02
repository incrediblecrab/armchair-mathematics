{
  "action": "deepen",
  "reason": "The hub tests placed fragment roots at distance two. A bridge places them at distance one: if each side forces a D within distance one of its root, the two D vertices are at distance at most three. Joining two copies of even one such fragment would give a counterexample.",
  "hypothesis": {
    "idea": "Two rooted fragments may have incompatible colourings across a bridge, even though each admits a low colour at its root.",
    "why": "Bridge compatibility has an exact test. For each colouring record the root profile p_i=min(s_i,dist(root,V_i)), taking p_i=s_i for an empty class. Two profiles p,q are compatible exactly when p_i+1+q_i>s_i for every colour i. Keep the whole set of attainable profiles per fragment: separate per-colour maxima need not be simultaneously attainable.",
    "compute": "Start with one-edge subdivisions of small cubic graphs, prioritizing Petersen and the diameter-three graphs requiring D. Compute exact profile sets and test every pair, including self-pairs. Then subdivide two or three distinct edges of the same cores, reserve one subdivision vertex as the output root, and attach known fragments by bridges at the others. Iterate on distinct profile sets, retaining a construction for each. For any incompatible pair, reconstruct the joined graph and independently certify UNSAT from its original-graph distance CNF."
  }
}
