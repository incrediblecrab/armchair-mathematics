REPORT:

**None of the eleven sporadic actions is a counterexample.** Eight derangement proportions were computed exactly; for the three Fischer actions, exact lower bounds suffice to rule them out. The smallest of the eight exact values was \(1699/4608\), for \(M_{24}/M_{23}\). This closes the proposed sweep, not Question 2.24.

| \(G\) | \(H\) | Degree | Derangements \(D\) | \(\delta(G)\) on \(G/H\) |
|---|---|---:|---:|---:|
| \(M_{11}\) | \(\mathrm{PSL}_2(11)\) | 12 | 2,970 | \(3/8\) |
| \(M_{12}\) | \(M_{11}\) | 12 | 35,310 | \(107/288\) |
| \(M_{12}\) | \(\mathrm{PSL}_2(11)\), transitive on the 12 letters | 144 | 57,299 | \(5209/8640\) |
| \(M_{24}\) | \(M_{23}\) | 24 | 90,267,870 | \(1699/4608\) |
| HS | \(M_{22}\) | 100 | 22,562,694 | \(16279/32000\) |
| McL | \(M_{22}\) | 2,025 | 423,087,104 | \(300488/637875\) |
| \(\mathrm{Co}_2\) | \(M_{23}\) | 4,147,200 | 28,781,154,307,829 | \(16251357599/23887872000\) |
| \(\mathrm{Co}_3\) | \(M_{23}\) | 48,600 | 307,539,416,954 | \(86826487/139968000\) |
| \(\mathrm{Fi}_{22}\) | \(2\cdot\mathrm{PSU}_6(2)\) | 3,510 | — | \(\ge 3927417392599/11803240088640\) |
| \(\mathrm{Fi}_{23}\) | \(2\cdot\mathrm{Fi}_{22}\) | 31,671 | — | \(\ge 389330795103407091827/1223536152125184337440\) |
| \(\mathrm{Fi}_{24}'\) | \(\mathrm{Fi}_{23}\) | 306,936 | — | \(\ge 397637523067/1409646551040\) |

The \(M_{11}\) check recovered exactly \(4A,8A,8B\), each of size \(990\). For the larger exact counts, the calculation used \(1-\delta=\mathbb E_{h\in H}[1/F(h)]\), where \(F(h)\) is the number of fixed cosets. This follows by counting pairs consisting of an element and one of its fixed points, giving each pair weight \(1/F(h)\). Fixed points were counted in the Golay-code, Higman–Sims graph, and Leech-lattice models.

For the Fischer bounds, a point-stabilizer element fixes \(1+A+B\) points, where \(A\) and \(B\) count fixed commuting and noncommuting neighbours. Fixing a noncommuting neighbour also fixes the third transposition on its line, so \(B\ge2\) in the ordered-pair stabilizer. This bounds the error from counting only commuting neighbours. In the \(\mathrm{Fi}_{24}'\) calculation, even **discarding** the contribution from the 3,159 \(E_7\) configurations and using only the 351 reflection lines gives
\[
\delta-\frac{89}{325}\ \ge\
\frac{86662956197}{316451266560}-\frac{89}{325}
=\frac{19969849}{1582256332800}>0.
\]
Random words were used only to locate classes: their contributions were weighted by exact centralizer orders, with no credit for unexamined classes.
