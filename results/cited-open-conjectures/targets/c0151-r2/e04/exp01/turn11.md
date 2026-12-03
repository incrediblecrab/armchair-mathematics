REPORT:

**No counterexample. The four-pattern hypothesis holds for every dense \(K_4\)-free graph, and (3) holds for every graph with \(\omega=3\).** This does not decide the conjecture for \(\omega\ge4\).

One rational Gram matrix works for every graph tested by the hypothesis. In pattern order \(00,01,10,11\), set
\[
u=(0,1,-1,0)^\top,\qquad z=(5,4,4,-8)^\top,\qquad
K=\frac{48uu^\top+zz^\top}{96}.
\]
For each edge \(ab\), put \(p_{ab}(x)=2A_{ax}+A_{bx}\) and define
\[
Y_{xy}=\frac1m\sum_{ab\in E}K_{p_{ab}(x),p_{ab}(y)}.
\]
Edge orientation does not matter. Each summand is a Gram matrix, so \(Y\succeq0\).

**Exact certificate.** Let \(\delta=2m/n^2\), and let \(P_1\) be the probability that six independent uniform vertex draws contain a triple inducing exactly one edge. For every \(K_4\)-free graph with \(\delta\ge4/9\), the verified certificate gives
\[
\delta^2\left(\frac49-\frac{\|A+Y\|_F^2}{n^2}\right)
\;\ge\;\frac{17}{5898240}\,P_1.
\]
The six draws arise by expanding the squared norm using two root edges and one vertex pair. Sampling **with replacement** makes the identity exact for finite graphs. The independent integer verifier in turn 10 checked all 27,626 labeled \(K_4\)-free six-vertex masks. After subtracting 12 PSD flag quadratic forms and three nonnegative density terms, the symmetrized residual was zero on 7 isomorphism classes and positive on all other 113, with minimum positive numerator 612. The portable certificate is in turn 9; its decoded SHA-256 is `100b952e4e29f97633c8433e6f905572880e450425234fcd07b81f7a34687180`.

Since \(s^+=\min_{Z\succeq0}\|A+Z\|_F^2\), this proves \(s^+\le4n^2/9\) in the dense case. Below that density, \(s^+\le\operatorname{tr}(A^2)=2m\le4n^2/9\). Balanced \(K_{t,t,t}\) attain equality.

Averaging edges mattered: on \(K_3\times K_5\), with vertices adjacent exactly when both coordinates differ, every single-edge compression captures at most \(379/25\) negative energy, below the required \(20\). Yet the graph itself has \(\omega=3\) and \(s^+=72<100\). It defeats the single-edge test, not the conjecture.
