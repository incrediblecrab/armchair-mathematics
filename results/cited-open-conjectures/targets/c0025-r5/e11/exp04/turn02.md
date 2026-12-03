REPORT:

Neither \(\mathrm{PSU}_9(2)\) nor \(\mathrm{PSU}_{12}(2)\) on nonsingular lines is a counterexample. Both exact derangement proportions exceed \(11/25=143/325\), well above \(89/325\).

| Dimension | Action degree | Retained full-unitary classes | Exact \(\delta\) |
|---:|---:|---:|---:|
| 6 (control) | 672 | 23 | \(1764737/3870720\) |
| 9 | 43,776 | 169 | \(6794450988656011/15388284309995520\) |
| 12 | 2,795,520 | 1,387 | \(9018456057952590362617096289693/20428950179442973505954512896000\) |

I enumerated full-unitary classes by eigenvalue orbits under \(a\mapsto a^{-2}\) and their Jordan partitions. For each \(\lambda\in\mathbb F_4^\times\), the Hermitian form on \(\ker(g-\lambda I)\) has rank equal to the number of size-one Jordan blocks at \(\lambda\). Thus a class fixes no nonsingular line exactly when all three scalar partitions lack a size-one part. I retained those classes of determinant one and summed \(3/|C_U(g)|\) over them. This counts each full class even if it splits in \(\mathrm{SU}\); quotienting by the scalar center does not change the proportion.

The dimension-six control matches exactly. The proportion drops from \(0.455920\) at six to \(0.441534\) at nine and \(0.441455\) at twelve. This rules out both proposed actions, not the possibility of a counterexample elsewhere.
