{
  "action": "swarm",
  "reason": "Start with an exhaustive search by increasing total size, alongside a faster recurrence for larger families. The two methods can cross-check coefficients before any root count is trusted.",
  "hypothesis": {
    "idea": "Test whether the position of a repeated-label block matters: compare multiplicity profiles (p,1,…,1), (1,…,1,p), and profiles with two repeated blocks. Keep both parities of ee until the final floor operation.",
    "why": "Adding a new largest label appends an ordered forest to each old vertex. An odd number of appended children flips that vertex’s outdegree parity, so an early repeated block and a late one need not affect the same coefficient slices.",
    "compute": "For small N, enumerate plane tree shapes and admissible labelings for every composition of N, tallying (ee,oe) directly. Independently build a recurrence that appends forests of the new maximum label, tracking old vertices by level parity and outdegree parity and extracting the required block size. Cross-check the tables, then extend the block families. For each nonconstant slice P, form Q=P/gcd(P,P′) and use Sturm’s theorem: fewer than deg(Q) real roots certifies failure. Retain the profile, i, coefficients, and exact Sturm variation counts for verification."
  }
}
