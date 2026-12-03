REPORT:

**No counterexample exists in either proposed family.** All 289,136 parameter tests had certified positive margins. An exact trace calculation also rules out every untested choice of positive core sizes and clone multiplicities, including cases where a nonconstant connector eigenvector supplies \(\lambda_2\).

Write \(L=\lambda_1\), \(t=\lambda_2\), and let \(L=q_1>q_2\ge q_3\ge q_4\) be the four quotient eigenvalues. Outside the quotient, the eigenvalues are clique modes \(-1\), clone modes \(0\), and nonconstant port pairs \(\pm s\): the core joins vanish on port vectors of sum zero, leaving a bipartite adjacency block. An induced \(P_4\) gives \(t>0\), so \(t=q_2\) or \(t=s\).

**Exact certificate.** Set \(\phi(x)=x(x+1)\). From \(\operatorname{tr}A=0\) and \(\operatorname{tr}A^2=2m\), we have \(2m=\sum_i\phi(\lambda_i)\). Each intact port pair contributes \(2s^2\ge0\), and \(\phi(x)\ge-1/4\). After accounting for \(L,t,q_4\), the only unpaired terms are \(q_3\) if \(t=q_2\), or \(q_2,q_3,-t\) otherwise. Thus
\[
2m-L^2-(t+1)^2\ \ge\ L-t-1+\phi(q_4)-
\begin{cases}
1/4,&t=q_2,\\
3/4,&t\ne q_2.
\end{cases}
\]
The middle two cells of the symmetrized quotient have eigenvalues \(\pm d\sqrt{pr}\). Interlacing gives \(q_4\le-d\sqrt{pr}\). For every Paley connector and every binary connector with \(h\ge2\), \(d\ge2\), so \(\phi(q_4)\ge2\). The trace deficit is therefore at least \(L-t+1/4>0\).

For binary \(h=1\), there are no nonconstant label modes, so \(t=q_2\). If either clone multiplicity is at least two, an induced claw gives \(q_4\le-\sqrt3\). If \(p=r=1\) and both cores have size at least two, two induced triangles joined by an edge give the same bound. In either case the deficit is at least \(L-t+7/4-\sqrt3>0\). The remaining graph is \(K_2\) bridged to \(K_{b+1}\). Its induced \(P_4\) gives \(\phi(q_4)\ge1\), and \(L-t\ge1\): for \(b\ge2\), deleting the bridge endpoint in the larger clique gives \(t\le b-1\), while \(L\ge b\); for \(b=1\), the graph is \(P_4\) and \(L-t=1\).

Consequently \(2m>L^2+(t+1)^2\ge2L(t+1)\). The paper’s \(LR\ge m\) now gives **\(R>\lambda_2+1\)** throughout both families.

The closest trend is genuine but approaches equality from above. For binary \(h=2\), \(p=r=1\), and equal cores of size \(a\), the graph is regular and the exact margin is
\[
R-\lambda_2-1=\frac{24}{a+7+\sqrt{a^2+14a+1}}\sim\frac{12}{a}.
\]
This rules out the cloned-port hypothesis, not counterexamples in other graph families.
