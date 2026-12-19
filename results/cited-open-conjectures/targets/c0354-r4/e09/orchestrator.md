{
  "action": "deepen",
  "reason": "Test slack six exhaustively. Convexity in q and scaling along three residue classes reduce the search from 3,081 parameter pairs to at most four per p for p ≤ 20, without restricting the families tested.",
  "hypothesis": {
    "idea": "Every unsaturated six-bit trace table scores at most max(E,D), where E=L(p+6,3) and D=L(p+4,2)(q+3) are attainable product sizes for p≥q.",
    "why": "For fixed p, each table score is convex in q: its only quadratic term is a nonnegative multiple of binom(q,2). Since E is constant and D affine, test only 1, p, and the integers bracketing their crossing q*=E/L(p+4,2)−3, clipped to [1,p]. For p=3t+r≥18, r∈{0,1,2}, the crossing lies strictly between t and t+1. Along each endpoint ray q=1,t,t+1,p, every unsaturated row weight is a polynomial in t of degree at most two with nonnegative coefficients, so its ratio to t² is nonincreasing. The winning product divided by t² is increasing for t≥6 on each ray, as can be checked by expanding E or D. Thus p=18,19,20 certify the entire tail.",
    "compute": "Verify the crossing and monotonicity inequalities symbolically. At the remaining endpoints solve exact maximum-weight clique on (trace,A,B) vertices with A+B≤2: screen self-pairs, join distinct traces passing both pair tests, and weight by L(p,A)L(q,B). Saturated tables are already covered. Retain a checkable upper-bound certificate for each search; for any apparent gain, output the actual budgets, verify all pair tests, and compare the integer score strictly against the full split maximum M."
  }
}
