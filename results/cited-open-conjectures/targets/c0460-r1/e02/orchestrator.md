{
  "action": "deepen",
  "reason": "The radius bound gives a new necessary condition for failure: H must exceed the maximum number of leaves in any spanning tree. This tests whether degree irregularity can lower R without also forcing a smaller radius.",
  "hypothesis": {
    "idea": "Let L be the maximum leaf count of a spanning tree. Test whether H = n − 2R ≤ L for every connected graph.",
    "why": "A diameter path in an L-leaf spanning tree contains at most two leaves, so its length is at most n − L + 1. Thus 2rad(G) ≤ n − L + 2. If H ≤ L, then 2R = n − H ≥ n − L ≥ 2rad(G) − 2, proving the statement.",
    "compute": "Seek a constructive proof that some spanning tree has at least H leaves. In parallel with that proof attempt, rank compressed cores with large adjacent-degree disparities by H − L. A single tree with at least H leaves certifies safety; for unresolved graphs of order at least three, compute L exactly as n minus the minimum connected dominating set size. If H > L, test the original inequality using all eccentricities and exact edge-degree multiplicities: failure of the leaf bound alone is not a counterexample."
  }
}
