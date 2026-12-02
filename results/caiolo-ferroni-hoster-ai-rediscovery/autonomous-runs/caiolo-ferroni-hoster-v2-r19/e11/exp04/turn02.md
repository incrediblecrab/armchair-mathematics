REPORT:

**Neither marked spike dual is a counterexample.** Both rank-11 dual Chow polynomials have ten distinct strictly negative zeros. The joint placement of the marks changes every gamma coefficient, including the predicted constant difference \(1020-972=48\), but does not break real-rootedness.

| Relaxed odd transversals | Labeled flats after dualizing | Gamma coefficients, constant first |
|---|---:|---|
| \(b_1,b_2\) membership equal | 38,828 | \(1020,\ 1146209,\ 54142730,\ 404190593,\ 553543822,\ 71494127\) |
| \(b_1,b_2\) membership unequal | 35,836 | \(972,\ 1063137,\ 49903442,\ 371503673,\ 507736022,\ 65445143\) |

After replacing \(b_1,b_2\) by parallel classes of sizes \(3,4\), I enumerated all 20,480 complement occupancy vectors \(y\). I used binary support rank \(d(y)\) increased by one exactly on relaxed supports, retaining \(E\setminus y\) as a flat exactly when every single deletion from \(y\) preserved \(d(y)\). On these flats I solved \(QH^*=R\) with \(Q_j=(-1)^j(1+\cdots+x^j)\), \(R_j=(-x)^j\), weighting each contained complement \(w\le y\) by \(\prod_i\binom{y_i}{w_i}\).

**Exact root certificate:** Both gamma quintics are square-free and have Sturm variations \((5,0,0)\) at \((-\infty,0,+\infty)\). They even have the same alternating signs \((+,-,+,-,+,-)\) at \(0,-1/41,-1/8,-1/2,-1,-\infty\), isolating one root of each quintic in each gap. Since \(H^*(x)=(1+x)^{10}\Gamma(x/(1+x)^2)\), those five roots yield five negative reciprocal pairs for each matroid. This rules out the proposed pair, not the conjecture.
