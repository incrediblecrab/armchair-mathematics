REPORT:

No counterexample exists for triples \((\lambda,\mu,\nu)\) in which each partition has at most seven parts. The exact tangent-cone searches rule out both ways a base-three hive fiber could violate the conjecture in these ranks. Higher ranks remain unresolved.

| Rank | Exact infeasibility result |
|---|---|
| 5 | Testing all 1,114 oriented arrangement rays and applying 2,092 support cuts ruled out both exceptional cone types. Zero-padding covers smaller ranks. |
| 6 | All 216 remaining binary-plane supports were infeasible, ruling out lineality of dimension at least two. With all 521 coefficient-one Horn inequalities strict, 421 three-move cuts ruled out fiber dimension at least three. |
| 7 | All 105 binary pivot pairs were infeasible for lineality of dimension at least two. With all 2,042 coefficient-one Horn inequalities strict, the audited dimension search returned UNSAT on all 64 canonical first-side gap words. |

These exclusions have **no partition-size bound**: the highest slack bucket means “at least the threshold.” Each three-move cut certifies three distinct feasible nonzero integral displacements, hence at least four unit hives including the anchor. On a coefficient-one Horn equality, stretching factors into two lower-rank stretching functions. At base three their values are \(3\) and \(1\), and the base-one factor stays \(1\) by Fulton’s theorem.

Thus a base-three fiber in these ranks has dimension one or two. In dimension one, polynomiality and \(F(0)=1,\ F(1)=3\) give \(F(M)=2M+1\). In dimension two, an interior unit hive would have a two-dimensional linear tangent cone, which the searches exclude. Ehrhart reciprocity therefore gives \(F(-1)=0\); together with \(F(0)=1,\ F(1)=3\), this forces \(F(M)=\binom{M+2}{2}\). The proposed counterexample mechanism is ruled out through rank seven, not merely unobserved in a bounded sample.
