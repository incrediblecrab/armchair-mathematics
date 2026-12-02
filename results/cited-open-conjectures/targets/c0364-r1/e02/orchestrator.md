{
  "action": "deepen",
  "reason": "A fractional vertex is necessary for failure, but small boundary gaps do not target one. Reverse the search: fix a pattern of tight rhombi that forces a fractional vertex, then look for the smallest LR coefficients compatible with it.",
  "hypothesis": {
    "idea": "A boundary with coefficient 3 may lie near the edge of a known fractional hive vertex's feasibility cone, even if the original example has a much larger coefficient.",
    "why": "For a full-rank set A of tight rhombi, the vertex v_A(b) is linear in the boundary b. Its feasibility is given by linear inequalities, and its nonintegrality by congruences. Within this cone, adding a feasible integral boundary cannot decrease the LR count: saturation supplies an integer hive for the added boundary, and translation injects the old hives into the new fiber.",
    "compute": "Start from an explicit fractional hive vertex and extract a full-rank tight set A. Normalize determinant shifts, form its boundary cone exactly, and enumerate integral boundaries by Hilbert generators and their sums. Test fractionality using v_A(b); prune all descendants of any boundary with at least four integer hives. For each fractional case with exactly three, compute F(2) by exact LR tableau enumeration. If F(2) is 5 or 6, it selects the only possible branch: compute the exact hive dimension d and compare that branch through M=max(2,d), which suffices by polynomiality and F(0)=1. Report the explicit partitions, first mismatching scale, and exact counts; a fractional vertex alone is not a counterexample."
  }
}
