{
  "action": "deepen",
  "reason": "Complete the repeatedly deferred ten-vertex cographic census. The six eight-vertex controls passed, but the ten-vertex graphs give rank 11 and a quintic gamma polynomial. A cover-based computation makes the full census practical without enumerating flags or comparable pairs of flats.",
  "hypothesis": {
    "idea": "Some connected simple 4-regular graph D on ten vertices has a cographic matroid M*(D) whose gamma polynomial has a nonreal pair.",
    "why": "Overlapping two-edge cuts in successive subgraphs change the flat covers encountered by a single flag. This tests a different mechanism from the independently weighted line attachments already excluded.",
    "compute": "Enumerate all such D up to isomorphism and fix an edge order. At a flat F, form a fundamental-cycle basis of D\\F. Group remaining edges by their identical nonzero basis-incidence columns: each class C gives exactly one cover F∪C, labeled min(C). These minimum-edge labels form an EL-labeling, so beta(T) counts maximal chains with descent set T. Compute G by dynamic programming on covers, retaining the last label and whether the last comparison was an ascent. Weight each ascent by t, forbid consecutive ascents, and require the final comparison to be a descent. For each G, compare its squarefree degree with its exact Sturm count on (−∞,0), checking endpoints separately. For any apparent failure, return the graph's edge list and independently recompute H*=(B⁻¹Z)₀₁ with an exact root certificate. Otherwise report the census count as a finite exclusion."
  }
}
