REPORT:
The proposed first-moment test cannot yield a counterexample. For **every** sequence of these join blocks, including arbitrary independent blow-ups, if \(D\to\infty\) and \(0<x\) satisfies \(xD=o(\log D)\), the exponential rate of the expected independent \(\lceil xN\rceil\)-set count is positive. In fact it is \((1-o(1))h(x)\), where \(h(x)=-x\log x-(1-x)\log(1-x)\) is the rate for *all* sets of that size. This rules out the requested negative-rate sequence, but does not establish either Lean answer.

Write \(d_B=2|E(B)|/m\), so \(D=td_B\), and put \(A_N=[z^{\lceil xN\rceil}]I_B(z)^{N/m}\). The key bound is
\[
\liminf_{m\mid N,\ N\to\infty}\frac{\log A_N}{N}
\;\ge\;h(x)-80d_Bx^2
\qquad\text{whenever }0<8x e^{64d_Bx}\le1. \tag{1}
\]

To count sets, take any nonempty induced subgraph \(J\) of \(B\). Give each independent set \(S\) of \(J\) probability \(\lambda^{|S|}/I_J(\lambda)\), with \(\lambda>0\). If its mean size is \(mx\), then
\[
\liminf\frac{\log A_N}{N}\ge \frac{\log I_J(\lambda)}m-x\log\lambda. \tag{2}
\]
Indeed, for \(L=N/m\) blocks, round down \(L\) times each set probability, assigning leftover copies to the empty set. The resulting total size falls short of \(\lceil xN\rceil\) by only \(O_J(1)\). Replace that many empty copies by singletons; enough are available since the empty set has positive probability. The multinomial count of arrangements has log divided by \(L\) tending to the entropy \(\log I_J(\lambda)-mx\log\lambda\).

**If \(d_Bx\le1/4\),** use \(J=B\). Write \(p=\lambda/(1+\lambda)\). A vertex is occupied with probability \(p\) conditional on all its neighbors being empty, and otherwise is unoccupied. Every marginal is therefore at most \(p\), and a union bound gives mean occupied fraction at least \(p(1-d_Bp)\). At \(p=2x\) this is at least \(x\), so by continuity some \(0<p\le2x\) gives mean exactly \(mx\).

Starting from the edgeless graph, inserting each edge multiplies the partition function by at least \(1-p^2\): conditional on all other vertices, its two still-nonadjacent endpoints are independently either blocked or available with occupation probability \(p\). Thus
\[
I_B(\lambda)\ge(1+\lambda)^m(1-p^2)^{md_B/2}.
\]
Since \(p\le1/2\), we have \(\log(1-p^2)\ge-2p^2\). Using (2) and \(\log(1+\lambda)-x\log\lambda\ge h(x)\) gives the stronger lower bound \(h(x)-4d_Bx^2\).

**If \(d_Bx>1/4\),** the larger side of the join is triangle-free and has at least \(m/2\) vertices. Remove vertices of degree greater than \(4d_B\); fewer than \(m/4\) can have such degree, by the degree sum. This leaves an induced triangle-free \(J\) with \(k\ge m/4\) vertices and maximum degree \(\Delta\le4d_B\).

For this \(J\), its mean occupied fraction \(\rho\) at \(0<\lambda\le1\) satisfies
\[
p\le \rho e^{4\Delta\rho}. \tag{3}
\]
To see this, choose a uniform vertex \(v\) and expose the independent set outside its closed neighborhood. Let \(a\) be the number of neighbors not blocked by the exposure. They are pairwise nonadjacent, so the conditional partition function is \(\lambda+(1+\lambda)^a\). Hence the conditional probability of occupying \(v\) is at least \(p(1+\lambda)^{-a}\), and the conditional mean number of occupied neighbors is at least \(pa/(1+\lambda)\). Averaging the latter gives \(\mathbb E a\le(1+\lambda)\Delta\rho/p\), since each occupied vertex is counted by at most \(\Delta\) neighbors. Jensen's inequality applied to the former gives
\[
\rho\ge p\exp\!\left(-\frac{(1+\lambda)\log(1+\lambda)}p\,\Delta\rho\right)
\ge p e^{-4\Delta\rho},
\]
proving (3).

Set \(u=mx/k\le4x\). At \(p_0=u e^{4\Delta u}\le4x e^{64d_Bx}\le1/2\), (3) gives \(\rho\ge u\), since \(y e^{4\Delta y}\) is increasing. By continuity, mean size \(mx\) is attained at some \(\lambda\le2p_0\le8x e^{64d_Bx}\). Now (2) and \(I_J(\lambda)\ge1\) give
\[
\liminf\frac{\log A_N}{N}\ge x\log(1/x)-x\log 8-64d_Bx^2.
\]
As \(h(x)\le x\log(1/x)+x\) and \(d_Bx>1/4\), this proves (1).

Finally, the exact overlay formula and (1) bound the lower exponential rate by
\[
t\bigl(h(x)-80d_Bx^2\bigr)-(t-1)h(x)=h(x)-80Dx^2.
\]
The upper rate is at most \(h(x)\), since there are only \(\binom N{\lceil xN\rceil}\) candidate sets. Along the proposed sequence, \(x\le\log D/D\) eventually and \(e^{64d_Bx}\le D^{o(1)}\), so (1) applies. Moreover \(Dx^2/h(x)\le Dx/\log(1/x)\to0\). Thus even before alteration the expected count has positive exponential rate at every sufficiently large stage. This is an obstruction to the **first-moment certificate**, not a claim that every labeling has a large independent set.
