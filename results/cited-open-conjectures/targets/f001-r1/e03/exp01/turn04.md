REPORT:

**No counterexample.** Every monomial coefficient is nonnegative for all 128 requested rank-8 gap words and all 17 requested rank-9 cases, with exactly \(n\) variables and \(\lambda_n=0\).

For each dominant target \((\alpha,k)\), write the signed Schur-to-monomial sum as \(P-Q\), where \(P\) and \(Q\) are the positive and absolute negative contributions weighted by Kostka numbers. Every target with \(Q>0\) had **strictly** positive net coefficient.

| Rank | \(\lambda\) tested | \(\lambda\) with negative Schur entries | Negative \((\lambda,\mu,k)\) entries | Targets \((\lambda,\alpha,k)\) with \(Q>0\) | Largest \(Q/P\) |
|---|---:|---:|---:|---:|---:|
| 8 | 128 | 21 | 470 | 40,931 | \(1/66\) |
| 9 | 17 | 15 | 8,196 | 1,138,194 | \(194127126/10545186615\) |

Both maxima occur for the staircase \(\lambda=2(n-1,n-2,\ldots,0)\). At rank 8, \(\alpha=(14,12,6,6,6,4,4,4)\), \(k=11\), gives \(66-1=65\). At rank 9, \(\alpha=(8,8,8,8,8,8,8,8,8)\), \(k=23\), gives \(10{,}545{,}186{,}615-194{,}127{,}126=10{,}351{,}059{,}489\).

The computation used vertical-strip Pieri expansion and alternant straightening, then interlacing-row branching for the exact Kostka sums. Reversed gap words were counted by rectangle complementation, which preserves \(P\) and \(Q\) separately. Outside the tested targets \(Q=0\), and symmetry covers nondominant exponent vectors.

Negative Schur terms do accumulate, but even at their strongest they cancel less than 2% of the positive contribution. The proposed mechanism is ruled out for these families; the evidence favors monomial nonnegativity without proving the general statement.
