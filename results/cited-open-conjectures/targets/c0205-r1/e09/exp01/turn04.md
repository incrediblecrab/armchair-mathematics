REPORT:
**The proposed \(P_5\sqcup P_4\sqcup P_3\sqcup P_2\) family is ruled out.** The exact maximum in a strongly 3-connected realization is **one simultaneously critical heavy arc out of ten**. Every such realization therefore has at least nine removable arcs. This excludes the specified family, not the general \(k\ge3\) analogue.

All 7,350 interface matchings were covered by 2,555 symmetry representatives. Across all 372,554 ordered cuts with \(|S|=2\), every matching supported all ten heavy arcs *individually* when each arc could use a different completion and strong connectivity was not required.

The decisive restriction comes from strong connectivity. In a sole-crossing cut \((L,S,R)\), if \(L\cap X\) and \(R\cap Y\) are both nonempty, the former needs at least \(3-|S\cap X|\) matching arcs leaving it, and the latter needs at least \(3-|S\cap Y|\) matching arcs entering it. No matching arc can serve both roles: it would be a second \(L\to R\) crossing. That requires at least \(6-|S|=4\) matching arcs, but there are only three. Hence \(L\subseteq Y\) or \(R\subseteq X\). Enumerating those cuts and imposing the pure side’s degree requirements left only three potentially critical arcs: \(y_2\to x_3\) (2 cuts), \(y_3\to x_4\) (5), and \(y_6\to x_6\) (6). The joint adjacency and connectivity test ruled out every pair.

**A realization attaining one** has the following out-neighborhoods in vertex order, with \(x_i=i\) and \(y_i=7+i\):
```text
0: 1 2 3       1: 2 6 12      2: 0 1 6       3: 0 4 5
4: 3 6 13      5: 3 4 8       6: 0 2 5       7: 0 1 8 13
8: 1 2 7 10    9: 3 4 7 13   10: 4 9 11 12  11: 5 9 10 12
12: 5 9 10 11  13: 6 7 8 11
```
It passed **1/1, 14/14, and 91/91** strong-connectivity checks for deletions of zero, one, and two vertices. Its sole critical heavy arc is \(10\to4\): take \(L=\{10,11,12\}\), \(S=\{5,9\}\), and \(R=V\setminus(L\cup S)\); the only arc from \(L\) to \(R\) is \(10\to4\). Testing all 106 deletion sets after each of the 49 arc deletions gave exactly **40 critical arcs and 9 removable arcs**.
