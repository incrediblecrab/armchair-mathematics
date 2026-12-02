{
  "action": "team",
  "reason": "Three untested profiles at the first unexcluded orders have t=k−z. In each, every heavy-arc witness has L∩X empty or R∩Y empty, so the two interiors can be searched independently without losing a counterexample.",
  "hypothesis": {
    "idea": "Test (k,n,z,x,y,h,t)=(3,15,0,7,8,11,3), (3,15,1,7,7,13,2), and (4,16,0,8,8,12,4) in parallel. The middle profile tests whether a single gateway can supply criticality missing from the matching-only cases.",
    "why": "The degree sums leave little freedom: in the first profile exactly one X vertex has indegree 5, and all Y vertices have outdegree 4. In the other two, every degree greater than k is exactly k+1. Once the heavy forest, matching endpoints and gateway incidences are fixed, a witness with L∩X empty depends only on the Y interior; the reverse test depends only on the X interior.",
    "compute": "Enumerate those fixed data up to relabeling, then enumerate degree-compatible interiors and record their heavy-arc witness masks. Join only mask pairs whose union covers every heavy arc. For survivors, try every inequivalent matching bijection and check strong connectivity on all 121 deletion sets at (3,15) or 697 at (4,16). Return adjacency rows, degree pairs and a separator for each heavy arc on success. On failure, report orbit coverage for each profile separately; these three exclusions would not close either order."
  }
}
