{
  "action": "synth",
  "reason": "The scalar-symmetry obstruction and smoothness of the zero fiber together can settle the total-degree ≤ 2 case in every dimension. Neither alone excludes all noncoordinate quadrics.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove in Lean that `QuotientIsPolynomialRing n F` and `F.totalDegree ≤ 2` imply `IsCoordinate n F` for `1 ≤ n`.",
    "why": "Write F = Q + L + c with Q homogeneous quadratic. Translating a critical point to the origin kills the linear part. If its critical value is nonzero, the p = 2 degree obstruction excludes the translated polynomial. If its value is zero, the hypersurface has tangent dimension n there, whereas polynomial (n−1)-space has tangent dimension n−1. Thus F has no critical point.",
    "compute": "Recover or reprove the p = 2 obstruction. For the zero-value case, differentiate X−a(b)=FH at the proposed critical point: the identity matrix would factor through an (n−1)-dimensional space. Then use the polar form B of Q: absence of a solution to B(x,−)=−L implies there is v in the radical of B with L(v)=1. In a basis ending in v, F=t+G in the last variable, and t↦t+G gives the required automorphism explicitly."
  }
}
