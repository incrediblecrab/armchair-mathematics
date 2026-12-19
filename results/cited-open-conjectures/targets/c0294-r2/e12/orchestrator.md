{
  "action": "deepen",
  "reason": "At (c,r,k)=(5,11,3), lowering the penalty for semidegree 3 admits just one unproved local case. If it is Hamiltonian and (5,5,6,6) remains the worst profile, every regular host has at least 419,821,875 Hamiltonian three-per-class selections.",
  "hypothesis": {
    "idea": "Every five-partite tournament with three vertices per class in which three vertices have minimum semidegree 3 and the other twelve have minimum semidegree at least 5 has a Hamilton cycle.",
    "why": "This is the only case newly admitted by the integer weights (48,48,30,15,6,0,0) at total weight <48. At profile (5,5,6,6), the weighted numerator is 2,363,700,000, and 15 times this is less than 48·165⁴.",
    "compute": "First maximize the weighted numerator over all sorted profiles in [0,11]^4 summing to 22. For the local case, split by the exceptional vertices’ class multiplicities: 3, 2+1, or 1+1+1. Check Hall obstructions and cuts of size at most two, then apply the optimal-factor exchange test to surviving cases with replayable UNSAT proofs. If a model survives the exchange test, decide Hamiltonicity directly by subset DP. A non-Hamiltonian local model refutes the proposed weight certificate, not the conjecture."
  }
}
