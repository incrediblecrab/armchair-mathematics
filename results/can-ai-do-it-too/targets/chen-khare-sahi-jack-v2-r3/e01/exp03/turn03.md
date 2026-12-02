REPORT:

No counterexample exists on the specified grid. For every \(a,b\in\{1/4,1,4\}\), \(d=6,\ldots,10\), and real \(u>0\) where all Muirhead generators through degree \(d\) are nonnegative, every degree-\(d\) normalized Schur cover difference is nonnegative.

I checked the six unordered pairs \((a,b)\) by exact univariate root isolation, testing signs both between roots and at the roots themselves. The numbers of Schur covers in degrees \(6,\ldots,10\) were respectively \(10,12,18,23,32\). The pair \((1,1)\) was infeasible because \(M_{(2)}-M_{(1,1)}=-2u/3\). For each other pair, the feasible \(u\) formed one interval whose upper endpoint strictly decreased with \(d\). In 24 of those 25 pair-degree cases, every target was strictly positive throughout the feasible interval.

The **only equality** was at \(a=b=4,\ d=6,\ u=19-4\sqrt{22}\), for the cover \(\lambda=(2,2,2,0)\succ\mu=(2,2,1,1)\). Writing \(S_\nu=s_\nu/s_\nu(\mathbf1_4)\), the exact evaluations at \(x=(4,4,1+i\sqrt u,1-i\sqrt u)\) are
\[
M_\lambda-M_\mu=\frac{16}{3}(u^2-38u+9),\qquad
S_\lambda-S_\mu=\frac{32}{15}(u^2-38u+9).
\]
Thus the target is exactly \(2/5\) of the source difference: they turn negative together. At that endpoint the source minimum is zero, the other 48 source generators are strictly positive, and the other nine Schur covers are strictly positive. This exhausts the proposed separation test, not Conjecture 4.
