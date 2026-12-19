{
  "action": "deepen",
  "reason": "Search every affine chart of a cyclic quartic, rather than fixing a projection or equally spaced coordinate. This family has many coplanar quadruples, so disjoint secants have opportunities to become parallel. Plane-count parity makes the chart search finite.",
  "hypothesis": {
    "idea": "Test 12-point subsets of the real projective configurations W_j=[1,cos θ_j,sin θ_j,cos(2θ_j−πc/n)], where θ_j=2πj/n. Start with 12≤n≤16 and 0≤c<gcd(4,n), covering all integral phases up to cyclic relabeling.",
    "why": "No three sites are collinear, and four distinct sites are coplanar exactly when their indices sum to c modulo n, by the product of the roots of the plane-section quartic. In an all-even chart, each secant direction must contain evenly many pairs. For parallel planes with occupancies r, the sum of binom(r,2) is therefore even. Its difference from the projection loss Σ(r−1) is odd per plane exactly at r=3 or 4. Thus every plane containing at least three sites needs a distinct parallel mate.",
    "compute": "Fix two distinct spanned planes P,Q sharing a site. Enumerate possible mates P′,Q′ among the spanned planes. The plane at infinity must contain both lines P∩P′ and Q∩Q′. Reject skew lines; coincident lines contain the shared site and are inadmissible. Otherwise the lines determine a unique chart plane H. Reject H meeting the subset. Use exact cyclotomic arithmetic, then check every surviving chart at all secant directions and cross-product normals. Report a counterexample only with its indices, H, and exact count certificate."
  }
}
