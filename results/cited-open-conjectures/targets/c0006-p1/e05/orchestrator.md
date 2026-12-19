{
  "action": "deepen",
  "reason": "Decide (3,10) at 22 vertices. The edge bound already gives R≤23, so either outcome settles the conjectured value here: an avoider proves equality, while a checked UNSAT certificate proves R≤22 and refutes the prediction of 23.",
  "hypothesis": {
    "idea": "Test whether every ordered colouring on 22 vertices without a red triangle contains a blue AP₁₀. Use an unrestricted SAT model rather than fixing a pentagon or a seed.",
    "why": "After an alternating path takes its outer edge, its next vertex lies strictly between the endpoints and its direction reverses. This gives an exact interval recurrence that shares subproblems across all 646,646 ten-vertex subsets.",
    "compute": "Let b(i,j) mean blue for i<j. Forbid red triangles. Let A_t(i,j) and B_t(i,j) mean that a blue inward-alternating path on t vertices starts i,j or j,i, respectively. Set A₂=B₂=b(i,j). Encode A_{t+1}(i,j)=b(i,j) AND (OR over i<p<j of B_t(p,j)), and B_{t+1}(i,j)=b(i,j) AND (OR over i<q<j of A_t(i,q)); empty ORs are false. Shared prefix and suffix ORs give O(10·22²) states. Forbid every A₁₀, but not B₁₀: the paper specifies only the first orientation. If SAT, publish the edge mask and independently count both forbidden graphs on all increasing tuples. If UNSAT, retain the reproducible formula and a checked refutation trace."
  }
}
