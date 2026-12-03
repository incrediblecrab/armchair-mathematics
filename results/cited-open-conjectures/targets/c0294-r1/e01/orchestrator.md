{
  "action": "extremes",
  "reason": "At c=5, r=2 is the first nontrivial part size, and r=3 is the first with an interior value 1<k<r. These cases are small enough to search over all orientations, not just symmetric constructions.",
  "hypothesis": {
    "idea": "Test (c,r,k)=(5,2,1), (5,3,2), and (5,3,1) for a regular orientation with no k-balanced cycle.",
    "why": "The k=1 cases test whether every transversal can fail to be strongly connected: a transversal induces a tournament, which is Hamiltonian exactly when strong. The k=2 case tests a distinct obstruction that a transversal search would miss.",
    "compute": "Use one Boolean variable per interclass edge and impose outdegree exactly 2r at every vertex; indegree is then also 2r. For k=1, forbid each of the 24r^5 directed cyclic orders on transversals. For k=2, repeatedly find a balanced cycle in the candidate orientation and add a clause requiring at least one of its arcs to reverse. If a candidate survives, output its orientation and independently certify absence by subset path DP counting simple directed cycles with exactly k vertices per class. Report UNSAT only for the specific triple exhausted."
  }
}
