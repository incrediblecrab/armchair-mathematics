REPORT:

**No counterexample occurs in the tested odd-necklace family.** The rail-parity reduction is exact, but the Boolean trace of \((T_{m,s}T_{m+1,t})^kT_{m,s}\) is nonzero for every \(m\ge2\), \(s,t\ge1\), and \(k\ge1\), for either choice of rail diagonal. The closing \(T_{m,s}\) is included. This rules out the family as a source of counterexamples, not counterexamples to Conjecture 1.4 in general.

**Exact certificate.** A degree-three guard forces its three neighbors to have distinct colors; giving it the fourth color also satisfies all three corners. Thus a guarded rail is exactly a path whose colors avoid both pole colors and differ consecutively. With distinct pole colors, the two available colors alternate. With equal pole colors, three colors are available and every allowed endpoint pair extends at every length \(j\ge2\).

Fix the hub at 0. Use the role walk \(I\to Q\to I\) repeated \(k-1\) times, followed by \(I\to Y\to Z\to I\). The two walks have sector words \(AB\) and \(ABA\), respectively, where \(A=(m,s)\) and \(B=(m+1,t)\). The following inner colors \((u,v)\) satisfy every rail relation on these walks for **both** diagonals of the quadrilateral \((\mathrm{hub},v_i,u_{i+1},v_{i+1})\). They also give three distinct colors to every guarded triangle \(u_i u_{i+1}v_i\).

| \(m\) | \(I\) | \(Q\) | \(Y\) | \(Z\) |
|---|---|---|---|---|
| even | (0,3) | (2,3) | (1,3) | (2,1) |
| odd | (1,3) | (0,3) | (2,1) | (0,2) |

For the outer certificate, rename the colors so the four roles’ \(u\)-colors are \(0,2,1,2\), respectively. Each three-digit entry below is \((b,L,R)\): junction color, preceding outer neighbor’s color, following outer neighbor’s color. The eight rows cover every length pair; \(5+\) means **any** length at least five.

| \(s\) | \(t\) | \(I\) | \(Q\) | \(Y\) | \(Z\) |
|---|---|---|---|---|---|
| 1 | 2, 5+ | 113 | 311 | 310 | 101 |
| 1, 5+ | 1, 5+ | 333 | 333 | 333 | 333 |
| 1, 5+ | 3, 4, 5+ | 313 | 332 | 330 | 113 |
| 2, 5+ | 2, 3, 5+ | 323 | 132 | 033 | 132 |
| 2, 5+ | 1, 4, 5+ | 313 | 133 | 031 | 101 |
| 3, 5+ | 1, 4, 5+ | 313 | 103 | 003 | 301 |
| 4, 5+ | 1, 4, 5+ | 313 | 103 | 001 | 103 |
| 3, 4, 5+ | 2, 3, 5+ | 323 | 112 | 001 | 311 |

To verify a step from \(bLR\) to \(cMN\) with inner colors \(u,w\), the junction test is \(|\{u,w,L,R\}|\ge3\). The fan test is \((b,R,M,c)\in F_d(w)\), where \(F_1(w)=\{(a,b,a,b):a,b\in\{0,1,2,3\}\}\). Extend each tuple \((a,b,x,y)\) to \((a,b,y,z)\) precisely when \(|\{x,w,z\}|=3\), the open-neighborhood test at the new internal vertex. The computed relation sizes were **16, 24, 36, 54, 81**, with \(F_5(w)=F_6(w)\) as sets; the deterministic recurrence therefore stabilizes. Every listed row passed all five steps, including \(Z\to I\).

As a direct check independent of the trace calculation, colorings were expanded on **864 full graphs** with 31–220 vertices. All **85,248 open neighborhoods** saw at least three colors.
