{
  "action": "deepen",
  "reason": "Nine terminals is the first unresolved size at k=3 for nonuniform weights. A single optimization per planar core can search all path profiles and separating weights jointly, rather than pricing sampled profiles.",
  "hypothesis": {
    "idea": "A paired-path profile on a nine-terminal planar triangulation has χ_f>7/3. Start with the triangular prism capped by one vertex adjacent to all four corners of each rectangular face, then test the other nine-vertex triangulations.",
    "why": "For label p_e, the two paths require the endpoint color sets to have symmetric-difference mass in [2p_e−2,2p_e] at palette mass 7 and vertex mass 3. Separation from this box detects fractional failure exactly, even when unit weights do not.",
    "compute": "Choose p_e∈{1,2,3,4}; enforce odd girth ≥9 for paths of lengths 2p_e and 9−2p_e by shortest-path constraints in the parity double cover. For every terminal mask m, let δ(m) mark its cut edges and impose h≥z·m+w·δ(m). Maximize Δ=3Σz_v+2Σ(p_e w_e−max(w_e,0))−7h with |z_v|,|w_e|≤1; binary label selectors linearize p_e w_e exactly. The known K8 all-p=3 failure is a positive control: z_v=−1, w_e=1, h=12 gives Δ=4. For any positive result, expand the planar graph, verify its odd girth, and extract integer vertex weights with exact maximum independent weight A satisfying 3W>7A. Count a core as excluded only with a certified nonpositive upper bound."
  }
}
