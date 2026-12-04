{
  "action": "deepen",
  "reason": "A first-moment bound could close (c,r,k)=(5,5,3) for every regular orientation, not just affine grids. It requires checking only 12 degree profiles and one Hamiltonicity criterion.",
  "hypothesis": {
    "idea": "Choose three vertices uniformly from each class, independently across classes. In the induced tournament H, put m(v)=min(d⁺(v),d⁻(v)) and W=Σ_v[(5−m(v))₊+(3−m(v))₊], where x₊=max(x,0). The proposed bound E[W]≤441/125<4 guarantees a choice with W≤3.",
    "why": "W≤3 forces H to be 3-strong. Otherwise delete two vertices to leave a directed cut. Its smaller side has s≤6 vertices. If s=1, that vertex has m≤2 and contributes at least 4. If 2≤s≤6, the total degree on that side in the cut’s missing direction is at most 2s+C(s,2)−1_{s=6}: six vertices must repeat a class. Its contribution to W is therefore at least 5s−2s−C(s,2)+1_{s=6}≥4. Since the largest part has size three, the connectivity–Hamiltonicity criterion for multipartite tournaments is the key final implication to verify.",
    "compute": "Conditional on retaining v, sort its four host outneighbor counts a_i∈{0,…,5}, whose sum is 10. For each of the 12 profiles, extract the induced outdegree distribution from 10⁻⁴∏_i Σ_j C(a_i,j)C(5−a_i,3−j)x^j. Verify that the maximum expected vertex score is 147/625, attained at (2,2,3,3), then check the exact hypotheses of the Hamiltonicity theorem. If both checks pass, Markov’s inequality certifies at least 11,800 Hamiltonian sets among the 100,000 balanced choices in every host."
  }
}
