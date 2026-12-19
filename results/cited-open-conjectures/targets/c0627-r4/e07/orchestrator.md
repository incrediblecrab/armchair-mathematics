{
  "action": "deepen",
  "reason": "At twelve support points, W=15 is the first token weight not covered by earlier searches. It leaves 23 ungrouped copies, so every carrier has two available except possibly one. This makes a lift-independent test possible before enumerating lifts.",
  "hypothesis": {
    "idea": "Every W=15 placement at (q,r,k)=(9,4,4) admits 36 terms summing to zero, either as twelve tokens or as ten tokens plus six ungrouped terms.",
    "why": "For a cap with h≥10 active residues, the h(h−1) ordered differences exceed the 80 nonzero residues. A collision gives a+b=c+d on four distinct carriers; a shared endpoint would force a collinear triple. Taking two copies from one side and one from the other gives six terms of residue sum zero. Choose the doubled side to avoid the deficient carrier. If ten-token sums cover all 81 residues, they can cancel the lifted sum of those six terms.",
    "compute": "Enumerate weighted cap orbits for (h,d)=(8,7),(9,6),(10,5),(11,4),(12,3). Test twelve-token feasibility by looking for three omitted tokens summing to the total token residue. On misses, compute ten-token coverage via five-token complements; for h≤9 explicitly test six-term choices at each possible carrier deficit. Retain incomplete-coverage cases for lift-specific testing. Count a counterexample only for an explicit length-68 lift with exact indexed DP count A_68(36,0)=0."
  }
}
