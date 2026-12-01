REPORT: No counterexample. All 162 rank-eight dual Chow polynomials tested have seven distinct negative zeros. More strongly, for every ternary case tested, **no nonnegative reweighting of the chains through the line flat \(L\) can produce a counterexample** if the chains avoiding \(L\) are held fixed.

The search covered all 502 point subsets with \(2\le s\le9\), in 12 affine orbits. At the ternary \(S\)-minimizer for each \(s\), it covered all 69 single-unit replacement orbits: 28 incident and 41 nonincident. Over \(\mathbf F_3\), **none of the 69 moves improved \(S\)** relative to its own unmoved subset: 12 tied and 57 increased it. Over \(\mathbf Q\), all 69 increased it. Reduction to \(\mathbf F_3\) lowered both the discriminant and \(S\) in all 81 matched comparisons.

**Exact root certificate.** Across both fields, the minima of \(8G(-1/2)\) and \(-1000G(-1/10)\) were respectively \(151179\) and \(382453\). Positive constant and leading coefficients therefore isolate one cubic root in each of \((-\infty,-1/2),(-1/2,-1/10),(-1/10,0)\). Each lifts to a negative reciprocal pair of \(H^*\)-zeros, with the seventh zero at \(-1\).

**Why the flat alone cannot cause a collision.** Its gamma polynomial is \(G_L=231+6187t+10019t^2\). For each ternary residual \(R=G-(s-1)tG_L\), set \(P_w=R+w\,tG_L\). The exact bounds over all 81 residuals are
\[
8P_w(-1/2)\ge149748+1431w,\qquad
-32^3P_w(-1/32)\ge14600742+48579w.
\]
The constant and leading coefficients stay positive for every \(w\ge0\), so these two separators certify three distinct negative roots throughout. The actual flat contribution lowered \(S\) relative to the residual in all 81 cases, but cannot destroy real-rootedness by increasing its weight alone.

**Best case:** all 12 ternary line indicators and all nine unmodified point units, truncated to rank eight. Its gamma vector is \((34074,3739926,29251448,25651372)\), with
\[
S=\frac{8489243333764253438205883}{1326309720462541947609},
\]
an improvement of about \(18.38\%\) over the logged benchmark. Theorem 4.1 independently gives
\[
H^*(x)=34074(1+x^7)+3978444(x+x^6)
       +48666632(x^2+x^5)+151997566(x^3+x^4).
\]
Thus varying the point subset improved the benchmark; moving one unit at fixed flat weight did not. This family favors Conjecture 7.3, without settling it in general.
