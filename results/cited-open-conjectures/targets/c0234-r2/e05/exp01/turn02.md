REPORT:

**The block hypothesis holds.** Over \(\mathbb F_4=\{0,1,\omega,\omega^2\}\), with \(\omega^2=\omega+1\), use the block \((\omega,1,\omega,\omega,\omega^2)\) followed by unit weights. Exhaustive search with nonunit first and last weights found no qualifying blocks of widths 1–4 and exactly four of width 5.

The exact cycle matching polynomials for this block are \(Q_6=z^6+z^4=z^4P_2\) and \(Q_7=z^7=z^4P_3\). Appending unit weights gives \(Q_{N+2}=zQ_{N+1}+Q_N\), so these two values certify \(Q_N=z^4P_{N-4}\) for every \(N\ge6\). In particular, \(Q_N=z^N\) for every \(N=2^s+3\), \(s\ge2\), by \(P_{2^s-1}=z^{2^s-1}\).

**Direct certificate at \(N=19\):** Start at the all-zero edge. Use the 19-term increment word \((1,\omega^2,\omega,\omega,\omega,\underbrace{1,\ldots,1}_{14})\) twice, alternating left and right continuously, starting left. At each step add the increment to that endpoint’s color, hold the opposite endpoint fixed, and recover the coordinates from (1) in increasing index order. At both \(k=33\) and \(k=34\), all adjacency residuals were zero, the final edge was the all-zero edge, and the walk visited exactly 19 distinct vertices on each side. Thus the certificate is a 38-cycle in each graph. The paper’s lower bound gives **\(g(D(33,4))=g(D(34,4))=38\)**. This confirms these cases, not a counterexample to the conjecture.
