{
  "action": "deepen",
  "reason": "The evidence points toward the bound being true. A clique larger than d need not force a vertex to be dropped: keep the whole clique during path construction and choose d-element facets afterward.",
  "hypothesis": {
    "idea": "Every pair of facets can be joined by a sequence of clique bags of size at least d, with consecutive bags overlapping in at least d−1 vertices and each vertex appearing in one interval. This would imply the exact n−d bound.",
    "why": "Try induction on rank with a stronger lemma: from any starting bag, reach a target vertex set S at a vertex y, retaining in the final bag every previously seen neighbor of y. At rank one, jump from C to {y} ∪ (C ∩ N(y)). At higher rank, fix a bag vertex x nearest S and apply the lemma in the ambient flag link of x to reach a neighbor one step closer to S. The retention property prevents a dropped vertex from reappearing in the next phase; graph distance excludes it from all later phases.",
    "compute": "Audit the induction using the full induced neighbor graph even when its truncation has rank one. Take S to be the destination facet, then finish inside the link of the first reached y; retention must prevent revisits at this splice. Finally extract a facet path: at each bag transition replace only departing vertices, drawing replacements from the overlap until at most one departure remains. If the interval invariant holds, every exchange introduces a fresh vertex, certifying length at most n−d."
  }
}
