{
  "action": "deepen",
  "reason": "Search a cyclic family that starts at order 16 for k=3 and also tests larger k. It has only three heavy-arc orbits, while ℓ=k+1 allows witnesses using low copies on both sides. The smaller-order exclusions do not settle this family.",
  "hypothesis": {
    "idea": "Set d=k+1. Use four vertex classes P1,P2,Q1,Q2 indexed by t modulo d. At each t put P1(t)→Q1(t), P1(t)→Q2(t), and P2(t)→Q2(t). The only reverse cross-arcs are Qa(t)→Pb(t+δ), for one choice of a,b,δ. Allow arbitrary shift-invariant loopless arcs within P=P1∪P2 and within Q=Q1∪Q2.",
    "why": "Require (indegree,outdegree)=(k,k+1) on P and (k+1,k) on Q. Then every arc except the three forward cross-arc orbits is critical by degree. Those forward arcs form d disjoint four-vertex paths in the heavy forest.",
    "compute": "Test k=3,4,5. Encode internal arcs by shift masks and require a cut for one representative of each forward orbit in which that arc is the sole crossing after fewer than k vertex deletions. Do not impose shift symmetry on the cuts. Reject disconnected candidates by adding their violated cut constraints. For any survivor, output the masks, the exact connectivity check over all deletion sets of size below k, and per-arc witnesses obtained by translating the three cuts or using the degree-k endpoint."
  }
}
