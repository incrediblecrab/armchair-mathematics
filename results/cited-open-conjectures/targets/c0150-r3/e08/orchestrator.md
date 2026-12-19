{
  "action": "deepen",
  "reason": "A two-branch exchange gives an exact equality criterion, not just a matching coefficient prefix. It extends both the single-branch move and the equal-size quartet search: one ratio table tests every pair of hosts, even when their orders differ.",
  "hypothesis": {
    "idea": "For rooted trees A,B,C,D, join their roots along the path B–A–D–C. Swapping B and C may preserve the stable specialization without preserving the unrooted tree.",
    "why": "Let J(U,V) be the stable specialization after joining the roots of U and V by an edge. Deleting the central edge A–D gives the product J(A,B)J(D,C). The colorings to subtract, where the roots of A and D have equal colors, contribute identically after the swap: B and C are both constrained against that same color. Thus the swap preserves the specialization exactly when J(A,B)/J(A,C) = J(D,B)/J(D,C).",
    "compute": "For each of the 136 unordered pairs of distinct rooted trees B,C through order 5, bucket all rooted hosts A through order 17 by the ratio, using J(A,B)=S_A S_B−L(F_A F_B). Use both modular evaluations from the log; reevaluate zero denominators rather than discarding hosts. For every surviving pair A,D, construct both trees and compare unrooted canonical forms. For any nonisomorphic survivor, retain both edge lists and compute the full integer polynomial D_n S for each. This tests trees through order 44."
  }
}
