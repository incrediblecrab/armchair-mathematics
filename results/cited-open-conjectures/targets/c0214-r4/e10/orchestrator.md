{
  "action": "deepen",
  "reason": "The evidence favors positivity. A corner-deletion recurrence can test tip densities beyond width 12 without enumerating strict chains. A negative density at even one rational point would lead to a finite counterexample.",
  "hypothesis": {
    "idea": "The tip density stays nonnegative even for wide cores with many simultaneously removable corners, where the corner-deletion recurrence has its largest negative terms.",
    "why": "Split the interval zeta matrix at the marked tip into diagonal blocks A,D (tip absent, present) and crossing block B. The refined chain formula gives (1−x)AH+xHD=B for the matrix H of tip densities. Multiplying by the two Möbius inverses makes the recurrence local: a nonzero Möbius entry removes an antichain, with sign determined by its size.",
    "compute": "Set H(singleton)=1 and H(disconnected)=0. For connected C of size n>1, let F_min be the sum of (−1)^(|S|+1) H(C\\S) over nonempty subsets S of its minimal cells excluding the tip; define F_max analogously. Use H(C)=x F_min+(1−x) F_max. Cross-check against the two logged density polynomials, then memoize exact evaluations on width ≥13 cores with irregular boundaries and many corners. At x=a/q, q^(n−1)H(a/q) is integral. If a value is negative, take e=ka, h=k(q−a) and increase k until the exact beta moment is negative; report the resulting strict partitions and independently certify their slope from strict-chain counts. A negative deletion sum or Bernstein coefficient alone does not count."
  }
}
