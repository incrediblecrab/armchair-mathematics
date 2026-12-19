{
  "action": "team",
  "reason": "Start with k=3, the first open case, but also test larger k near n. The key distinction is that an arc leaving a vertex of outdegree k or entering a vertex of indegree k is automatically critical; every other arc needs a cut witness.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: unrestricted small digraphs at k=3; two-block constructions at k=3 with outdegree 3 on one block and indegree 3 on the other; and near-complete digraphs with n-k in {2,3,4}.",
    "why": "In the two-block construction, arcs from the indegree-3 block to the outdegree-3 block are the only ones needing nontrivial cut witnesses. In the near-complete regime, deleting k-1 vertices leaves only 3 to 5 vertices, making all possible witness cuts easy to enumerate.",
    "compute": "For the unrestricted search, start at n=4 and increase n using an exact SAT encoding. For every partition (U,S,W) with U,W nonempty and |S|=k-1, require an arc from U to W. Require every selected arc to be the unique U-to-W arc for at least one such partition, and require d+(v)>k or d-(v)>k at every vertex. Independently certify any candidate by listing its arcs and degree pairs, checking strong connectivity after every deletion of k-1 vertices, and recording one private cut (U,S,W) per arc. Report infeasibility only for parameter pairs exhaustively tested."
  }
}
