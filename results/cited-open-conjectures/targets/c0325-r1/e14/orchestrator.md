{
  "action": "deepen",
  "reason": "No counterexample is known from these runs. The smallest unresolved (1,8,11) stratum has exactly 12 off-pencil red secants. All 11 blues must own a secant, so exactly one blue owns two and the other ten each own one.",
  "hypothesis": {
    "idea": "Use the unique double owner to test the remaining 12-secant red types over their full real realization spaces.",
    "why": "The double owner q is the intersection of two red secants with disjoint red supports. For every other blue b, the line qb contains either p or exactly one red. That red cannot belong to either secant owned by q. Those secants use at least four of the eight reds, leaving at most five possible lines qb, including qp. Thus each of the ten remaining secants has at most five candidate owner points once the reds are fixed.",
    "compute": "Branch on the two secants defining q and assign one candidate to each remaining secant. Enforce distinctness, the blue-pair line conditions and red unsafety by exact determinant constraints in the red coordinates; retain special parameter values rather than testing only generic samples. For each surviving realizable sign cell, verify niceness from the definitions and enumerate every base. A counterexample needs a wrong histogram or two distinct minimal common upper bounds at every base."
  }
}
