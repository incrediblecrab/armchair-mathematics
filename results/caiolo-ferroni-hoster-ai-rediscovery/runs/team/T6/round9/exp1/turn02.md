REPORT:

No counterexample. All 127 nonempty fibre unions and all 511 square-class controls in \(\mathrm{PG}(5,5)\) have rank six and **five distinct negative dual Chow zeros**. In every case, \(\Gamma(t)=a+bt+ct^2\) had positive coefficients. The minimum of \(b^2-4ac\) was \(22{,}861{,}701{,}423{,}480{,}625\), attained by the base locus \(A=B=0\) alone. Thus both \(\Gamma\)-zeros are negative and distinct; each gives a negative reciprocal pair of \(H^*\)-zeros, and the fifth zero is \(-1\).

| Unique maximizer in each scan | Points | \((a,b,c)\) | Exact maximum \(4ac/b^2\) |
|---|---:|---|---|
| Fibre unions | 2450 | \((16449312625,23356097180,5524451640)\) | \(908734321080539550/1363768188704009881\approx0.666341\) |
| Square-class controls | 2375 | \((15739410250,22724002610,5466716280)\) | \(3441715610050954800/5163802946192868121\approx0.666508\) |

The winning fibre union **excludes the base** and keeps \(A/B\in\{0,2,3,\infty\}\). It is one of the 96 fibre masks unavailable to the square-class scan. Adding the base lowers its ratio to \(0.664533\). The winning control keeps the class pairs \((0,N),(S,S),(S,N),(N,0),(N,S)\) of \((A,A+B)\), where \(S,N\) denote nonzero squares and nonsquares. Both winners beat the best \(A\)-only and \((A+B)\)-only ratios (\(0.663325\) and \(0.660331\)), but neither approaches the failure threshold of \(1\).

The exact computation used \(1,19,158,382,158,19,1\) ambient subspace orbits by rank. I computed all-rank containment counts before filtering, retained each subspace exactly when its selected points outnumbered those in every one of its hyperplanes, and applied Theorem 4.9 to the resulting flag counts. A separate Möbius recursion verified every constant coefficient. **H1 is exhausted at \(q=5\):** distinguishing exact fibres improved on either single-form control, but not on the best joint control. The evidence favors Conjecture 7.3 without proving it.
