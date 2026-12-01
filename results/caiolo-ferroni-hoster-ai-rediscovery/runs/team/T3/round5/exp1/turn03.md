REPORT:

**H1 is excluded for every admissible parameter, not just the requested grid.** For every prime power \(q\ge2\), every eligible prime \(j\) with \(2j\le |PG(5,q)\setminus p|\), and every selection of the proposed blocks, the dual Chow quintic has **five distinct negative zeros**. This supports Conjecture 7.3 but does not prove it for other matroids.

On the requested grid, I minimized the discriminant exactly over all feasible integer block counts for **935** pairs \((q,j)\). Seven-point blocks strictly improved the minimum over six-point blocks alone in **301** cases, but never made it nonpositive. For each of the four \(q\)'s the minimum increased strictly with \(j\). The grid minimum was
\[
D=299097136378058289
\]
at \(q=3,\ j=7\), with 15 small blocks and one large block. Its gamma polynomial was \(83702341+684176655t+504766524t^2\).

**All-parameter certificate.** Put \(L=\binom j5\) and let \(v_0=(a,b,c)\) be the base gamma vector. The attainable vectors lie in the triangle with vertices
\[
v_0,\qquad v_1=v_0-L(1,52,136),\qquad
v_2=v_0-L(1,45,317/3).
\]
For \(u=(A,B,C)\) and \(v=(A',B',C')\), set \(P(u,v)=BB'-2(AC'+A'C)\). I certified that all nine vertex coordinates and all six pairings \(P(v_i,v_h)\), including the diagonal, are strictly positive. By bilinearity, every convex combination \(v\) therefore has \(D=P(v,v)>0\).

For the exact sign check, I computed the base by (4.6–4.7), set \(N=q+\cdots+q^5\), and substituted \(j=(14+Ns)/(2(1+s))\), covering \(7\le j\le N/2\). After scaling each vertex by \(360[2(1+s)]^5\), I expanded the coordinates and pairings in \(s^t\binom{q-2}{u}\). **Every coefficient was nonnegative.** At \(u=0\), the least coefficient over all powers \(t\) was \(5692688640\) for coordinates and \(4429503139277301350400\) for pairings, giving strict positivity also at the limiting endpoint. Finite differences at \(q=2,\ldots,82\) determine these expansions exactly: the base has degree at most 15 in \(q\) and five in \(j\), so the scaled pairings have \(q\)-degree at most 80.

Thus the gamma quadratic has two distinct negative roots. Each lifts to a negative reciprocal pair of quintic roots, and the fifth root is \(-1\).
