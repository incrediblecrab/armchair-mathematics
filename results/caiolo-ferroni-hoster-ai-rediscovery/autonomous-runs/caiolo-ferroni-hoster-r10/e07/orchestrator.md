{
  "action": "deepen",
  "reason": "Test a shared plane where the two branches see different incidences. In PG(2,q³), a line can contain no q-rational point, one, or a full q-rational line. These cases affect flat chains at several ranks and are absent from the equal-field and shared-point tests.",
  "hypothesis": {
    "idea": "Let Q=q^k. In F_Q^(a+b−3), take coordinate subspaces U,W of dimensions a,b meeting in a coordinate 3-space L. Represent the matroid by all q-rational projective points of U and all Q-projective points of W, identifying duplicates. Start with q=2, k=3 and all ordered 5≤a,b≤10 with a+b−3≥9; then compare k=2 and q=3.",
    "why": "The Q-span of a right flat can meet L without containing any shared point. Keeping its actual intersection with L, rather than just its shared points, captures how such a flat can acquire rational points farther up a chain.",
    "compute": "For left and right flat subspaces X,Y put J=Y∩L and A=J∩F_q³. Compatible pairs satisfy X∩F_q³=A and have rank dim_q X+dim_Q Y−dim_q A. Group by the two dimensions and the actual subspace J. For each J′≥J, count superspaces on each side with prescribed plane intersections A′=J′∩F_q³ and J′ by Gaussian binomials, then multiply. Solve DH*=V exactly. For a suspected failure, report (q,k,a,b), the exact Γ, and Sturm variations proving its square-free part has fewer negative roots than its degree."
  }
}
