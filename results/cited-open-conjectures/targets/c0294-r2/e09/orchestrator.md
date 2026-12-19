{
  "action": "deepen",
  "reason": "A path-splicing argument can close (5,r,3) for every r≥382 without a semidegree score. It also gives a concrete test at r=9, where that score stalls.",
  "hypothesis": {
    "idea": "Use one class as pivots. Join pivot x to a directed four-vertex path P through the other classes when x points to its first vertex and its last vertex points to x. A bipartite 6-cycle on three pivots and three vertex-disjoint paths splices into a 3-balanced directed cycle. The paths need not use the same class order.",
    "why": "At least 3/8 of transversals are Hamiltonian: a nonstrong five-vertex tournament has a source or sink, and regularity plus AM–GM bounds the expected number of sources and sinks by 5/8. Randomly align the four nonpivot classes into r disjoint tuples. Each tuple has at most five directed Hamilton paths; choose the one completed by the most pivots. Some alignment therefore gives average bipartite degree D≥3r/40. A 6-cycle-free graph with r vertices per side has D≤1+√(2r−1), which is already smaller for r≥382.",
    "compute": "Verify the extremal bound by fixing a pivot x: the graph between N(x) and the other pivots has at most 2(r−1)+|N(x)| edges, since pruning otherwise leaves degrees ≥3 on pivots and ≥2 on paths, yielding a four-edge path closed by x. Sum over x. Then test r=9 without fixing an alignment: for each pivot triple, seek three disjoint paths completing its three pairs. Use each splice found as a 15-arc blocking clause in a regular-orientation search. A splice-free survivor is only a candidate; certify it against all 3-balanced cycles before reporting a counterexample."
  }
}
