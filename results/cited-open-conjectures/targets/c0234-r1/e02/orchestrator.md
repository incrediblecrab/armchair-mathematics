{
  "action": "deepen",
  "reason": "At (k,q)=(22,4), an unrestricted search costs only 3^12 + 3^13 paths per starting edge. Unlike matching-profile enumeration, it can certify absence as well as produce a witness.",
  "hypothesis": {
    "idea": "Test whether Λ_{22,4} has a 26-circuit despite the failure of profiles with at most two exceptions.",
    "why": "Removing a chosen edge LR from a 26-circuit leaves a 25-step walk. Split it into 13 steps from L and 12 from R. A circuit through LR exists exactly when the two paths meet at the same vertex with distinct predecessors and neither starts along LR.",
    "compute": "Start with the zero edge. Using (1), enumerate all 3^12 backtrackless paths from R that avoid LR on the first step, storing each full endpoint and its possible predecessor colors. Stream the 3^13 analogous paths from L and test for an equal endpoint with a different predecessor color. On a hit, output the color sequences and replay the circuit under (1). On a miss, report the exact compatible-pair count and reproducible enumeration; certify global absence only after proving edge transitivity for this graph or checking representatives of every edge orbit."
  }
}
