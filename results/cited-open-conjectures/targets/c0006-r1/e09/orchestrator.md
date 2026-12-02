{
  "action": "team",
  "reason": "The checked equality R_ord(MC₅,AP₆)=23 gives a new constraint at (6,6): deleting any five of 28 vertices still leaves a red MC₅ in any blue-AP₆-free colouring. Two cheaper searches can test larger alternating paths and the possibility that the conjecture overestimates R_ord(MC₄,AP₇).",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a 28-vertex (6,6) avoider containing two disjoint red MC₅s; a counterexample obtained by changing block sizes in the 24-vertex (4,8) witness; and failure in either direction at (4,7).",
    "why": "The two-cycle constraint is necessary, not a restriction: find one red MC₅, delete it, and apply the 23-vertex equality again. Blue-clique blow-ups preserve red-MC₄ avoidance because consecutive vertices of a red increasing path must occupy strictly increasing blocks. At (4,7), the circular-host exclusions settle neither direction.",
    "compute": "1. At (6,6,28), split SAT by the 126 relative orders of two disjoint red MC₅s (name the cycle containing the first marked vertex first). Leave their absolute positions and all other edges free. For each vertex outside a marked cycle, forbid red edges to both endpoints of the cyclic gap containing it: insertion would give a red MC₆. 2. On the (4,8) base, search nonnegative block sizes totalling C(4,ℓ) for ℓ=9,10,11. Whenever a blue APℓ uses q_i vertices of block i, exclude every size vector with m_i≥q_i for all i; the same path survives in all of them. 3. Run unrestricted SAT at (4,7,20): checked UNSAT refutes the predicted 21 downward; if SAT, search at 21 for an upward counterexample. Independently count both forbidden patterns in every claimed avoider, and proof-check any decisive UNSAT result."
  }
}
