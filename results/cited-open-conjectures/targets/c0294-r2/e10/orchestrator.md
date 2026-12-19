{
  "action": "deepen",
  "reason": "At r=9, lowering only the penalty for semidegree 2 from 8 to 5 brings the mean at profile (4,4,5,5) down to 15·25,861,920/84⁴ < 8. This leaves one precise Hamiltonicity question on 15 vertices rather than a search over 45-vertex hosts.",
  "hypothesis": {
    "idea": "Every five-partite tournament with three vertices per class is Hamiltonian if exactly one vertex v has minimum semidegree 2, at most two others have minimum semidegree 4, and all remaining vertices have minimum semidegree at least 5.",
    "why": "These are exactly the cases newly admitted by score < 8 with penalties (8,8,5,3,1,0,0). For m≥2 the new penalty equals (5−m)₊+(4−m)₊, so the existing cut bounds still exclude smaller sides of sizes 3 through 6. A side of size two has semidegree sum at least 2+4=6, exceeding its cut bound of 5. Thus any two-vertex deletion that destroys strong connectivity must isolate v on one side.",
    "compute": "First maximize the revised score over all r=9 degree profiles and check that 15M<8·84⁴. Then reverse all arcs if necessary so v has indegree two, and split on whether its two inneighbors share a class. Test exactly whether D−v must contain a Hamilton path starting at an outneighbor of v and ending at either inneighbor; closing that path through v is equivalent to Hamiltonicity. Require a replayable UNSAT proof or an explicit failing orientation. A failing 15-vertex orientation refutes only the local hypothesis, not the conjecture."
  }
}
