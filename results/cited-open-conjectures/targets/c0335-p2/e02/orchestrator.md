{
  "action": "deepen",
  "reason": "The smallest observed spectral gap occurs at Δ = 5, n = 56. Both degree sequences in that comparison have only 14 nonleaf vertices, so every realization can be tested without sampling.",
  "hypothesis": {
    "idea": "A non-breadth-first realization of either the complete tree’s degree sequence or its closest tested competitor has smaller distance spectral radius than the complete tree C.",
    "why": "The competitor’s breadth-first realization raises the Wiener index by only 2. That realization minimizes the Wiener index for its sequence, but this alone does not rule out a different realization with smaller spectral radius.",
    "compute": "Enumerate all 3,159 unlabeled trees H on 14 vertices. Assign target degree 5 to every vertex except one marked vertex of degree 3, or except two marked vertices of degree 4. Reject assignments with deg_H(v) above target; otherwise attach target(v) − deg_H(v) leaves at v. This is exhaustive because deleting the 42 leaves from any realization recovers its marked core. Skip C itself. Discard T when 2W(T)/56 ≥ U(C). For survivors, use the exact distance quotient with singleton core vertices and one cell for the leaves at each parent. Refine rational Perron bounds, resolving ties algebraically if needed. Report a counterexample only with its marked core and exact bounds U(T) < L(C)."
  }
}
