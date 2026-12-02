REPORT:
**The lifting obstruction is false: \(g(D(19,5))=g(D(20,5))=24\).** Of 780 normalized length-24 circuits through the zero edge at level 19, exactly 348 lift closed at level 20. Neither parameter is a counterexample to Conjecture 1.

With the first new color on each arm fixed to 1, the search enumerated \(4^{11}\) paths of length 12 from \([0]\) and \(4^{10}\) paths of length 11 from \(\langle0\rangle\). There were 780 matches on the full level-19 endpoint; all had different predecessor colors. Orienting each circuit to traverse \([0]\to\langle0\rangle\) first gives these exact counts:

| Displacement \(V\in\mathbb F_5\) | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Normalized | 348 | 112 | 117 | 97 | 106 |
| With both color scalings restored | 5,568 | 1,728 | 1,728 | 1,728 | 1,728 |

**Rebuildable zero-bin witness.** Starting at the all-zero left vertex, the successive pairs of vertex colors \((l_0,r_0)\) around one circuit are
\[
(0,0),(1,1),(2,0),(1,2),(2,4),(3,0),
(4,1),(3,0),(2,1),(3,4),(2,2),(1,1).
\]
At each step take the neighbor of the indicated color, solving (1) in increasing coordinate order modulo 5; on a new left vertex set \(l_1=l_2\) immediately after computing \(l_2\). After the last right vertex, take left color 0. The replay returned the **all-zero level-20 vertex**, with \(V=\sum(l'_0-l_0)r_{18}=0\bmod 5\). All \(24\cdot19=456\) adjacency residuals vanished, and the 24 vertices were distinct even after projection to level 19. Thus the circuit attains the paper’s lower bound at both levels.
