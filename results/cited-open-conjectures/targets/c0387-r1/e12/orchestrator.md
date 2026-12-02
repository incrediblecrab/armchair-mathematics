{
  "action": "deepen",
  "reason": "Test ordinary stable-set polytopes just outside the chordal result. The proposed cores have h*=(1+t)^q, so every higher γ-coefficient starts at zero. Overlapping attachments preserve both hypotheses without forcing the graph to be chordal.",
  "hypothesis": {
    "idea": "Start with a complete q-partite graph with two vertices per part. For each clique F choosing one vertex from each of q−1 parts, add m_F independent vertices whose neighborhood is exactly F. Test asymmetric patterns using several different omitted parts.",
    "why": "Every maximal clique has size q, so the all-ones point has unit facet slacks in (q+1)STAB(G). The core has no induced four-vertex path, and each new vertex is simplicial. Putting the core first therefore gives a perfect order: a new vertex on an induced four-vertex path must be an endpoint later than its neighbor. The perfectly orderable graph theorem supplies a quadratic triangulation. An induced four-cycle in the core puts these examples outside the chordal exclusion.",
    "compute": "First exhaust q=3 and m_F∈{0,1}: there are only 2^12 labeled patterns before symmetry reduction. For each k, sum over nonnegative integer core coordinates x with Σ_parts max(x_i,x_j)≤k, weighting each assignment by ∏_F(k+1−Σ_{v∈F}x_v)^{m_F}. With d=2q+Σm_F and s=d−q, counts through ⌊s/2⌋ determine every γ_i exactly. Then test repeated attachments and sparse q=4 patterns, prioritizing extensions of any non-real-rooted numerator. For any negative, recompute the full numerator and extract an explicit regular flag unimodular lifting."
  }
}
