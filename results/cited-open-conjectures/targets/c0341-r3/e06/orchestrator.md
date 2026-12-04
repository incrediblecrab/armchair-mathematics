{
  "action": "deepen",
  "reason": "The octahedron interval test covered one scaffold at one k. Paired paths give a way to search all subdivision profiles on a fixed planar core at once, including obstructions invisible to unit weights.",
  "hypothesis": {
    "idea": "Some small planar triangulation admits individually consistent edge-overlap intervals but no joint fractional coloring at the target. Start with the pentagonal bipyramid and the other 7–8 vertex triangulations at k=2,3; then try the icosahedron at k=3.",
    "why": "Put g=2k+3. Replace each core edge e by private paths of lengths 2p_e and g−2p_e, with 1≤p_e≤k+1. This loses no subdivision counterexample on that core: process one edge at a time, first capping an overlong path at g−1 if even or g−2 if odd, then shortening it to the shortest same-parity terminal walk. Adding the complementary path now preserves odd girth: any odd cycle using it needs a return of at least the chosen length. A coloring of the strengthened graph extends over the original longer path by backtracking.",
    "compute": "Write M=2k+1. For terminal masks m let δ(m) be the core cut vector. Define Q={½Σ_m x_mδ(m): x≥0, Σx=M, Σ_{m containing v}x_m=k for every v}. The path extension criterion gives target feasibility exactly when p belongs to Q+[0,1]^E. Search for an integer p outside it by maximizing c·p−Mβ−kΣ_v y_v−Σ_e max(c_e,0), subject to ||c||₁≤1 and β+Σ_{v in m}y_v≥c·δ(m)/2 for every mask. Binary-encode p to linearize c·p exactly. Enforce odd girth by separating shortest odd closed walks in the parity double cover. For a positive optimum, publish the core and p, expand the graph, and extract rational vertex weights with exact maximum independent weight A satisfying kW>MA."
  }
}
