{
  "action": "deepen",
  "reason": "A strict win at any length from 53 through 57 extends to 13 hits at length 57, where the benchmark still has only 12. Testing that single length covers the entire first unresolved plateau.",
  "hypothesis": {
    "idea": "Every feasible 13-hit pattern in positions 0 through 56 contains a four-index subset whose genus-one curve has rank zero. Such a subset reduces the search to finitely many progressions without a height cutoff.",
    "why": "Since Q(51)=11, the first six and last six positions must each contain at least two hits. That gives only 225 initial choices of two anchors at each end. At length 53 the corresponding quartet is forced: {0,1,51,52}.",
    "compute": "Start with the endpoint quartets. For indices translated to {0,u,v,w}, use the curve v(Xu²−X0²)=u(Xv²−X0²), w(Xu²−X0²)=u(Xw²−X0²), with base point (1,1,1,1). Where rank zero is certified, enumerate all rational torsion points and test every nonconstant progression over its actual 57-position window. Only then exclude that quartet. For remaining patterns, enforce the known subwindow bounds and test additional quartets until an exact coverage check succeeds or leaves uncovered patterns. Certify a win with integer a,q and 13 distinct square indices; report an uncovered pattern as unresolved, not as a win."
  }
}
