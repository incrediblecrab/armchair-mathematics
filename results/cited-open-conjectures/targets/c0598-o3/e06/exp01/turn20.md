REPORT:
**The movable guard pair does not always suffice for a specified dominating join. Its smallest failure has 13 vertices, but that graph has unrestricted cop number exactly 3.** It refutes the proposed strategy, not Sivaraman’s conjecture. No finite counterexample to the conjecture was found.

**Explicit graph.** Let \(Q\) be the \(3\times3\) rook graph: its vertices are \((i,j)\in\mathbb Z_3^2\), with distinct cells adjacent when they share a row or column. Add vertices \(z,s_0,s_1,s_2\). Join \(z\) to all three \(s_t\), and join \(s_t\) to precisely the cells with \(i+j=t\pmod3\). Add no other edges. Use the dominating join \(A=\{z\}\), \(B=\{s_0,s_1,s_2\}\). For every guard pair \(z,s_t\), the six missed cells induce **exactly one \(C_6\)**. Thus the same connected component \(Q=G-D\) supplies the obstruction for every switch.

Exact enumeration gave **189 induced \(P_5\) vertex sets and zero induced \(P_6\)**. The evasion fixed point used unordered cop placements with repetitions, allowed all passes, and allowed the cops to exchange guard duties.

| Game | Legal openings | Evasion states: initially → fixed point | Openings covered at fixed point |
|---|---:|---:|---:|
| Three cops maintaining the specified split | 36 | 117 → 117 | 36 |
| Two unrestricted cops | 91 | 405 → 405 | 91 |
| Three unrestricted cops | 455 | 1,281 → 0 | 0 |

For each retained state \((C,r)\), every legal joint move to \(C'\) had a reply in \(N[r]\) retained at \(C'\): **2,286** move challenges checked for the restricted game and **10,920** for unrestricted two-cop evasion. The unrestricted upper bound also has a direct certificate: **\((0,0),(1,1),s_1\) dominate the graph**. Hence \(c(G)=3=6-3\).

**Search boundary.** The pinned-hole enumeration admitted \(P_6\)-free completions for 35 of 35 symmetry classes at \(C_4\), 57 of 57 at \(C_5\), and 290 of 311 at \(C_6\). No component of order at most seven survived even the relaxation in which the guard pair can forbid just one chosen vertex per turn. With four guards’ vertices in \(D\) and an eight-vertex component, neither split size admitted restricted evasion. This rules out a smaller fixed-split failure: \(|D|\le3\) gives a dominating opening, and \(|D|\ge5\) leaves at most seven vertices outside \(D\) on a graph of order at most 12.

At component order nine and \(|D|=4\), all **182** tested \(P_6\)-free completions for a \(2+2\) split gave restricted capture. For \(1+3\), **10,758** gave restricted capture and **five** gave restricted evasion; all five came from the rook component, and none defeated three unrestricted cops. On the explicit graph above, the designated split loses even though \(D\) is a *minimum* connected dominating set. The other **45 of 46** minimum-order dominating join splits win. The distinction is therefore **which join the cops guard**, not whether every guard pair misses a hole in the same component.
