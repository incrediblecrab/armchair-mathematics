{
  "action": "deepen",
  "reason": "Test overlapping transversal matroids. Unlike the nested truncations and line gluings already tested, these let several local rank constraints compete around a cycle. Unequal block sizes can be searched symbolically without enumerating the ground set.",
  "hypothesis": {
    "idea": "Use the edges of a graph G as matching slots. At each vertex v place m_v elements, each matchable to any incident edge; a set is independent if it can be matched to distinct slots. Start with K_{3,3}, K_5, and K_{3,4}, of matroid ranks 9, 10, and 12 when m_v≥deg(v). Test whether unequal growth rates of the m_v force a Newton inequality failure for Γ.",
    "why": "Writing d_v=deg(v), a flat contains either all m_v elements of type v or at most d_v−1: a matching can never use more than d_v. Thus for m_v≥d_v the flat types are fixed, but their extension multiplicities vary. Along any flat chain those multiplicities have total degree at most d_v−1 in m_v, so a finite interpolation grid captures arbitrarily large imbalances.",
    "compute": "For a count vector a, compute its rank as min over U⊆V of |⋃_{v∈U}δ(v)|+Σ_{v∉U}a_v, where δ(v) is the set of incident edges. Retain a as a flat exactly when every available single-element increment raises rank. In KH*=B weight each superflat type b≥a by ∏_v binom(m_v−a_v,b_v−a_v). Interpolate Γ on d_v≤m_v≤2d_v−1, then substitute m_v=d_v+t^{w_v} for small nonnegative integer weights modulo graph symmetry. Look for a negative leading term in g_i²−g_{i−1}g_{i+1}, where g_i=[y^i]Γ; also Sturm-test finite specializations since log-concavity is only necessary. For any failure, give explicit integer sizes, recompute H* by the original Möbius convolution, and certify its exact real-root count."
  }
}
