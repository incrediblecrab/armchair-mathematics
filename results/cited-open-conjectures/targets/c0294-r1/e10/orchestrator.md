{
  "action": "deepen",
  "reason": "At (5,11,3), lowering w₄ from 25 to 22 leaves only six new absolute-score histograms to test. Parity makes this a narrower target than a fresh Hamiltonicity search.",
  "hypothesis": {
    "idea": "Every non-Hamiltonian three-per-class selection still has cost at least 40 with weights (0,1,4,11,22,35,34).",
    "why": "A newly subthreshold selection must have exactly one |x|=4 and residual cost 15–17. All remaining |x| are at most 3, and their weights have the same parity as x. Since the remaining scores sum to ±4, the residual cost is exactly 16. Thus the counts (n₁,n₂,n₃) can only be (12,1,0), (8,2,0), (4,3,0), (0,4,0), (5,0,1), or (1,1,1).",
    "compute": "First maximize the exact hypergeometric mean over all sorted root profiles summing to 22; the balanced profile is below 40 by 26040/1089². If the maximum is below 40, fix the exceptional root to have indegree two by arc reversal and test the six histograms for a non-Hamiltonian realization. Require replayable exclusion certificates, or return an explicit 15-vertex realization with an exact Hamilton-path subset-DP check. Such a realization refutes only the weight bound; exclusion of all six, together with the prior bound, settles (5,11,3) positively."
  }
}
