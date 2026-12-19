{
  "action": "deepen",
  "reason": "At (k,n,x,y)=(3,12,4,8), one of the three heavy-tree shapes is impossible. There are nine internal X-arcs, so some x receives arcs from all three other X-vertices. If a heavy tail y sends to all four X-vertices, deleting y→x leaves three internally disjoint paths y→x′→x. No two-vertex deletion can witness criticality of that arc.",
  "hypothesis": {
    "idea": "Neither remaining heavy-tree shape admits a strongly 3-connected completion in which every heavy arc is critical.",
    "why": "The eight Y-vertices have positive heavy outdegrees summing to 11. After excluding a tail of degree four, the only profiles are (3,2,1,1,1,1,1,1) and (2,2,2,1,1,1,1,1). Fixing the three-edge light matching F leaves only 27 choices for D[X]: each matched X-tail omits one of its three possible internal arcs, and the unmatched tail omits none.",
    "compute": "Fix F and enumerate the two tree profiles H and the 27 internal X choices up to relabeling preserving F. Reject any x of total indegree below four. Only Y→Y arcs remain unknown: each y needs internal outdegree 4−d_H⁺(y) and internal indegree 3−d_F⁻(y). Impose these margins and require every heavy arc to be the sole forward arc of some ordered cut after two vertex deletions, with all witnesses using the same completion. For each survivor check strong connectivity after every deletion of at most two vertices. Return an arc list, degree pairs, reachability results and per-arc deletion witnesses for any hit; otherwise report exhaustive rejection counts separately for the two profiles."
  }
}
