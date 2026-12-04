{
  "action": "synth",
  "reason": "The 13-index example defeats the quadruple tests alone. It has not been shown to survive the certified six- and seven-index exclusions simultaneously. Testing their union could settle N=57 without another modulus cutoff.",
  "hypothesis": {
    "idea": "Every 13-hit pattern in a 57-term window contains an affine copy of a pattern already excluded for normalized q>1,000,000.",
    "why": "The exclusions transfer under dilation as well as translation. On indices u+d h, the local parameter is (a+uq)/(dq). Since gcd(a,q)=1, its reduced denominator is still a multiple of q. Thus a certified local parameter list with only small denominators rules out every such placement.",
    "compute": "Reconstruct and verify the forbidden patterns rather than relying on aggregate counts. Encode 13 selected indices in [0,56], anchor the first at 0, and forbid every fitting translated, reflected, or dilated placement. If unsatisfiable, retain a checkable proof excluding N=57 only. If satisfiable, report an explicit surviving index set and its unresolved six-hit subsets; the set alone is not a counterexample."
  }
}
