REPORT:

**No counterexample: every unequal-order, equal-Perron-radius center join on \(21\le n\le199\) has strictly larger gap than some balanced double comet of the same order.** This rules out the proposed mechanism throughout the interval left open by the paper. It does not settle the conjecture for other trees.

For branch orders 6–14, exact Perron-root bucketing found **6,462 resonant pairs**, representing 996,460 attachment choices. Interlacing gives \(\lambda_2=r\) exactly. Let \(G_n\) be the smallest order-\(n\) comet gap. For \(n=21,\ldots,28\), the minimum tested ratio \(g(T)/G_n\) lies strictly between \(m_n/256\) and \((m_n+1)/256\), where respectively
\[
m_n=(1621,2042,3786,2877,5097,5036,6479,14721).
\]
Thus even the closest case in this enumeration misses by a factor greater than six.

An explicit near miss at \(n=21\) has \(r^2=(7+\sqrt{13})/2\). For the first branch, attach four leaves and a three-edge handle to one hub; root it at the handle tip. For the second, start with the path \(v_0,\ldots,v_6\), attach two leaves at \(v_1\), a two-edge pendant path at \(v_2\), and one leaf at \(v_3\); root it at \(v_6\). Connect both roots to a new vertex. Its gap ratio to \(C(5,11)\) lies in \((1621/256,1622/256)\).

The exclusion extends beyond the enumerated pairs. For smaller branch order \(h\le17\), bounding the partner’s diagonal resolvent below by \(x/(x^2-1)\) left only four smaller-branch cases, at orders \(n=22,22,24,26\). **None** had a larger partner in its certified Perron-root interval. For \(18\le h\le98\), the paper’s Perron-mass and path bounds, with rational \(r^2\)-intervals of width \(1/32\), left only ten rooted brooms. Retaining the center and one partner edge extends each broom handle by three edges, so the resulting Perron-root increase is a lower bound on the joined gap. Exact root isolation gave a gap-to-comparator ratio greater than \(32694852/26819401>1\) even for the weakest of these ten certificates. This exhausts the possible smaller branch orders, since unequal orders require \(n\ge2h+2\).
