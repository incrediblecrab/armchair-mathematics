{
  "action": "team",
  "reason": "The last unresolved order-11 profile is (5,6,0) with q=4. Its forward arcs contain a three-matching: deleting a cover of size at most two would block A from B. The fourth arc meets zero, one, or two matching edges, giving three exhaustive parallel branches.",
  "hypothesis": {
    "idea": "Test whether any ten-edge heavy tree admits a strong completion in which all ten heavy arcs are critical. Split by forward graph: 4K2, P3+2K2 (both orientations of P3), and P4+K2.",
    "why": "Fixing the heavy tree, the forward graph, and the unique indegree-five vertex in A determines every internal row and column sum. A witness for a heavy arc then imposes only forbidden entries in the A→A and B→B matrices. This tests whether the ten witnesses can coexist, not just whether each is possible separately.",
    "compute": "For each placement up to class-preserving symmetry, enumerate partitions (X,S,Y) with |S|=2, no forward crossing, and exactly the tested heavy arc crossing X→Y. Choose one partition per heavy arc, branching first on the arc with fewest choices. After each choice, forbid the internal X→Y entries and prune if either loopless matrix fails its prescribed-sum flow test. For surviving branches, search feasible fills until one passes all 67 vertex-deletion checks or all are excluded. Report counts by forward shape; for any survivor, return adjacency masks and one explicit separator per arc."
  }
}
