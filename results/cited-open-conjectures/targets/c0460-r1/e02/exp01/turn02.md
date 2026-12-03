REPORT:

**The leaf hypothesis is false:** an explicit graph has \(H=240\) but \(L=239\). It is **not** a counterexample to \(R\ge\mathrm{rad}-1\).

Start with \(K_{15,225}\), calling the two sides *hubs* and *supports*, respectively. Attach one private leaf to each support. The graph has \(n=465\). Its edges consist of 225 degree-\((1,16)\) pairs and 3,375 degree-\((16,225)\) pairs, so
\[
R=\frac{225}{4}+\frac{3375}{60}=\frac{225}{2},
\qquad H=465-2R=240.
\]

Every connected dominating set must contain all 225 supports: omitting one leaves its private leaf either undominated or isolated in the set. The supports are independent, so at least one hub is also needed. Adding any one hub suffices. Thus the minimum connected dominating set has size 226, giving \(L=465-226=239\).

The eccentricities are exactly 2 at every hub, 3 at every support, and 4 at every private leaf. Hence \(\mathrm{rad}=2\) and the original margin is \(R-\mathrm{rad}+1=223/2>0\).

**Trend:** using \(a=t^2-1\) hubs and \(k=a^2\) supports in the same construction gives \(R=2k/t\), \(L=k+a-1\), and \(H-L=1+k(1-4/t)\). For \(t=3,4,5\), the exact gaps are \(-61/3,\ 1,\ 581/5\). The leaf-bound violation is unbounded while the radius stays 2: this proof route is ruled out, but the original inequality remains unresolved.
