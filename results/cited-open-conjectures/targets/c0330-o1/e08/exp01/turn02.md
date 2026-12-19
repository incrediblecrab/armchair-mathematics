REPORT:

**The two-outsider hypothesis is ruled out.** Across all 21 symmetry cases, **0 of 4,055,436** pairs of degree-7 outsider neighborhoods passed a necessary repair test. Every completion has 86 edges, one below the conjectured \(10+5\cdot13+\operatorname{sat}(13,P_6)=10+65+12=87\), but none is saturated.

Choose a matching edge \(uv\) disjoint from the two degree-7 outsiders \(x,y\). Any newly created copy in \(G+uv\) must use \(uv\). No degree-9 outsider can be a center: even the repaired endpoints have complement degree \(8\), while a center of an 11-vertex copy can have at most \(18-11=7\) complement neighbors. Since \(u\) has only three host neighbors in \(T\), it needs **both** \(x\) and \(y\) as centers. The copy must therefore avoid \(N_F(x)\cup N_F(y)\).

| Placement of \(x,y\) | Neighborhood pairs per defect position | Maximum vertices outside the union |
|---|---:|---:|
| Ends of the same matching edge | 213,444 | 10 |
| On different matching edges | 213,444 | 10 |
| One matched, one isolated in \(F[A]\) | 152,460 | 10 |

The uniform bound has a direct check: \(x,y\) have distinct neighborhoods already within \(F[A]=3K_2\cup K_1\), so their two seven-element neighborhoods have union of size at least eight. That leaves at most ten vertices, one short of a copy, regardless of the defect position in \(T\). No completion reached the path test. This excludes the specified family, not the full parameter row or the conjecture.
