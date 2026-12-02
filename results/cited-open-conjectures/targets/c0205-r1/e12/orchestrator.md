{
  "action": "deepen",
  "reason": "At k=3, n=15, eleven is the minimum possible number of heavy arcs. Equality forces z=0, t=3 and (x,y)=(7,8) up to reversal. The previous round tested construction families, not this unrestricted profile. A counterexample here would settle the higher-k analogue negatively, not refute the k=2 theorem.",
  "hypothesis": {
    "idea": "Test whether all eleven heavy arcs can be critical in one strongly 3-connected realization of this profile.",
    "why": "The degree sums fix every Y outdegree at 4 and the X indegrees at six 4s and one 5. Since t=k, the three X→Y arcs form a matching, and every heavy arc must have a witness on the Y side or the X side. This permits an exact search without assuming a construction.",
    "compute": "Enumerate all admissible heavy forests up to color-preserving isomorphism, including isolates. Fix the matched endpoint sets and exceptional X vertex up to symmetry. For each Y subset U, let H(U) be its heavy heads. A pure Y witness for y→x requires y∈U, x hit only by y in U, and at most 3−|H(U)| external Y neighbors of U. Enumerate those boundary choices and use bipartite flow to reject forbidden-arc patterns incompatible with the fixed interior degree sums; apply the dual test on X. Join only compatible witness masks covering all eleven arcs. For surviving interior completions test all six interface pairings and all 121 deletions of at most two vertices. Return adjacency rows and a separator per heavy arc for a success, or auditable orbit coverage and refutations for an exclusion."
  }
}
