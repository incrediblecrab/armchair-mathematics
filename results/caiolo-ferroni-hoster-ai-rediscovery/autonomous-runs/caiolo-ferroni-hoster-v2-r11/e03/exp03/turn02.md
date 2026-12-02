REPORT:
No counterexample occurs among the 96 prescribed parameter choices. They give 58 distinct quartics \(G\). For every choice, \(G\) has four distinct negative roots, so the dual Chow polynomial \(H^*\) has eight distinct negative roots.

**Exact certificate.** All 96 quartics have positive leading and constant coefficients. The following minima over the 96 choices give a common sign test:

| Quantity | Exact minimum |
|---|---:|
| \(-G(-4)\) | 88,750,116 |
| \(4^4 G(-1/4)\) | 15,021,699 |
| \(-16^4 G(-1/16)\) | 20,244,357 |

Thus each quartic has one root in each interval cut out by \(-\infty,-4,-1/4,-1/16,0\). The exact Sturm test agreed in every case: the square-free part had degree \(4\), with \(V(-\infty)=4\) and \(V(0)=0\). Since \(H^*(x)=(1+x)^8G(x/(1+x)^2)\), each negative root of \(G\) gives two distinct reciprocal negative roots of \(H^*\).

**Computation and trend.** Hall rank and the one-element flatness test gave 361 flat types. I applied Propositions 4.6–4.7 with subflat multiplicity \(\prod_j\binom{v_j}{u_j}\), using actual block counts. Adjacency changed the polynomial without changing its root count: at \(L=8\), enlarging blocks \(\{1,2\}\) gave ascending \(G\)-coefficients \((50225,13273310,212473123,466058153,83982278)\), while enlarging \(\{1,3\}\) gave \((58475,14724660,230867573,499290128,88982278)\). The smallest Newton ratio \(4g_2^2/(9g_1g_3)\) occurred for the separated pair \(\{1,3\}\) at \(L=128\), and was still \(244670521196483152195452889/77328060746208220581883920>3\), well above the failure threshold of \(1\). This excludes the tested family as a source of counterexamples; it does not settle Conjecture 7.3.
