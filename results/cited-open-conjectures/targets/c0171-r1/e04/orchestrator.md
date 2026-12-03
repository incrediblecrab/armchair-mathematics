{
  "action": "deepen",
  "reason": "The corona defeats the leaf certificate but cannot be a smallest counterexample: deleting one private leaf strictly lowers R without changing the radius. Vertex deletion gives a stronger filter that also applies to leafless graphs.",
  "hypothesis": {
    "idea": "In a smallest counterexample, every non-cut vertex v whose deletion does not increase R must be the unique farthest vertex of some center, unless G−v is an even path. Distinct such vertices require distinct witness centers.",
    "why": "Write δ for the minimum degree and S_v = Σ_{u∼v} 1/√d_u. For non-cut v and n≥3, R(G)−R(G−v) ≥ S_v(1/√d_v−1/(2√δ)). Indeed, on each surviving edge uw, apply AM–GM to the endpoint factors √(d_u/d'_u) and √(d_w/d'_w), where d' denotes degree after deletion. The total increase charged to each neighbor u of v is at most 1/(2√(δ d_u)). Thus every v with d_v≤4δ passes the R test. Minimality then forces rad(G−v)<r unless the even-path exception applies. A center of G−v is within r−1 of every surviving vertex in G, so v must be its unique vertex at distance r.",
    "compute": "First handle G−v an even path separately, retaining its exact deficit rather than discarding it. Then target 2-connected cores with Δ≤4δ: absent that exception, every vertex needs a distinct witness, so every vertex is a center and the unique-farthest relation pairs vertices at distance r. Search irregular graphs subject to these pairing constraints, without assuming the pairing is an automorphism. For larger degree ratios, impose witnesses only where the bound or exact deletion difference permits. Certify any survivor by edge-type counts and exact eccentricities."
  }
}
