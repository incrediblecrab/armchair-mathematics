REPORT:

**No counterexample among the 180 projective quadrics tested.** For every \(6\le r\le14\), every odd prime \(q\le31\), and both prescribed values of \(\delta\), the dual Chow polynomial had **\(r-1\) distinct, strictly negative zeros**. The exact Sturm certificate was uniform: for \(S=H^*/\gcd(H^*,(H^*)')\),
\[
\bigl(\deg S,\;V_S(-\infty),\;V_S(0)\bigr)=(r-1,r-1,0),\qquad H^*(0)>0.
\]
There were 140 distinct coefficient tuples; the two determinant classes agreed in every odd rank, as expected.

**Incidence audit.** At \((r,q)=(6,3)\), direct enumeration of subspaces in reduced row-echelon form, testing whether their actual isotropic points span them, agreed with the type-based incidence counts for all 28 parent types. The table gives \(H^*\) in ascending coefficient order as \((a,b,c,c,b,a)\).

| \(\delta\) | Flat counts, ranks 0 through 6 | Coatom count × points per coatom | \((a,b,c)\) |
|---|---|---|---|
| 1 | \(1,112,4816,27720,10731,364,1\) | \(112\times31,\;252\times40\) | \((1535274,15427593,43208577)\) |
| 2 | \(1,130,5785,30500,11011,364,1\) | \(130\times49,\;234\times40\) | \((2066715,20072367,55482822)\) |

For the full grid, hyperplane walks passed through **all** subspace types before division by the complete-flag count and filtering to point-spanned subspaces. Proposition 4.6 then gave \(F^*\); Proposition 4.7 gave \(H^*\), the polynomial actually tested. The retained coefficient and Sturm records have SHA-256 `6ce560d641223a0434e9403786fda447b1a6270610167dbe600cc04014fefc23`.

The closest roots at each rank occurred at \(q=31\). The minimum ratio of consecutive ordered root magnitudes decreased with rank, but even its grid-wide minimum, at \(r=14\), lay in the certified interval \([1.042014021,1.042014022]\). Thus the proposed finite family is ruled out as a source of counterexamples; the result supports Conjecture 7.3 without settling it for arbitrary matroids.
