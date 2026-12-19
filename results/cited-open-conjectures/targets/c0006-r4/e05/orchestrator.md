{
  "action": "deepen",
  "reason": "At (k,ℓ)=(4,8), the conjectured value is 25 and the verified 24-vertex witness leaves a single unrestricted decision. An avoiding colouring on 25 refutes the conjecture; checked UNSAT establishes equality for this pair.",
  "hypothesis": {
    "idea": "Test whether an avoiding colouring exists on 25 vertices without requiring it to extend the 24-vertex witness.",
    "why": "An alternating traversal starts at an extremum. Removing that vertex switches the starting side, so interval flags can detect blue AP₈ exactly without a clause for every 8-tuple.",
    "compute": "Forbid red ab,bc,cd,ad simultaneously for every a<b<c<d. Let L_t(a,b) mean that [a,b] contains a blue left-first alternating t-tuple starting at a; define R_t symmetrically starting at b. Use L_t(a,b) = L_t(a,b−1) OR (blue(ab) AND R_{t−1}(a+1,b)), and R_t(a,b) = R_t(a+1,b) OR (blue(ab) AND L_{t−1}(a,b−1)). Undersized intervals are false; singleton-length flags are true on nonempty intervals. Only even L and odd R are needed. Forbid L₈(a,25) for every a. Use the known mask only for branching hints. If SAT, output the 25-vertex mask and independently count forbidden copies over all 12,650 quadruples and 1,081,575 octuples; if UNSAT, retain and independently check the proof."
  }
}
