{
  "action": "deepen",
  "reason": "Target nine-point complements with overlap 6–8. The results through order 24 can rule out hosts at much larger orders: a map to a small cyclic group need only preserve the additive equalities used by compatibility, not the ambient group order.",
  "hypothesis": {
    "idea": "Every surviving nine-point host either transfers to a certified small host or admits a direct bound of 512 after anchoring.",
    "why": "Translate a nonempty anchor so it contains 0. Every omission then lies in D−D. If an injection f:D→Z/m preserves all equalities of three-term sums, then φ(a−b)=f(a)−f(b) is well defined. Whenever x=g+u and y=g+v lie in (D−D)∩(g+D), the three-term relations give φ(x)−φ(y)=f(u)−f(v). Thus φ maps each compatible union injectively into one translate of f(D). Distinct omissions in the family stay distinct, even if φ collides elsewhere.",
    "compute": "Enumerate the overlap 6–8 run templates, prune by anchor-pool size, and split surviving strata on three-term equalities, including torsion branches. For each, seek f with m≤24 and verify a nine-row binary matrix has rank nine on every translate of f(D). If transfer fails, solve the anchored compatibility clique exactly. For any clique above 512, recover an explicit cyclic realization and certify the count and a host for every pair of maximal omissions, including self-pairs."
  }
}
