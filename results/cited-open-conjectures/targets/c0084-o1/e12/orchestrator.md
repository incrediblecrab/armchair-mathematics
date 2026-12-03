{
  "action": "deepen",
  "reason": "In type (3,4,∞), every start two covers below a positive corank-three point was itself positive through top length 12. The group is an amalgam of two finite dihedral groups over ⟨b⟩, which makes an all-length test possible at corank five, the first corank where lookup can fail.",
  "hypothesis": {
    "idea": "For every top w in type (3,4,∞), if x<z≤w have coranks five and three and q_w(z)>0, then q_w(x)>0.",
    "why": "This is stronger than lookup at corank five. If x is regular and none of its covers is positive, a missed positive point must have corank three: coranks at most two have zero defect. Thus an exception to the stronger hypothesis refutes lookup exactly when all covers of x are regular.",
    "compute": "Encode x and z by deleting at most five letters from a canonical reduced word for w. Build a finite-state test using the virtually free group's geodesic comparison automaton: deletion masks have bounded lag, and the one-letter deletion used to test a reflection edge has bounded length excess even when its result is not reduced. Count distinct group elements, not masks. Test emptiness for x<z with exactly five upward neighbors at x and more than three at z. If nonempty, impose zero defect at every cover of x before extracting a shortest witness; independently enumerate its full interval and all upward reflection neighbors for the exact certificate. If empty, retain the automaton and reachable-state certificate for the all-length exclusion."
  }
}
