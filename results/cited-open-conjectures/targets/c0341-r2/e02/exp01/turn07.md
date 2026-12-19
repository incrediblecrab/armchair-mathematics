REPORT:

No counterexample exists among subdivisions of **any simple planar core on at most six vertices**. For every integer \(k\ge2\), the exact computation gives the sharp bound
\[
\chi_f(G)\le \frac{4k+4}{2k+1}
=\frac{2k+1}{k}-\frac{1}{k(2k+1)}
\]
whenever the subdivision has odd girth at least \(2k+3\). Thus the gap is positive for every \(k\), though it tends to zero.

| Core | Edge-parity patterns | Orbits tested | Nonbipartite finite vertices of the length relaxation checked |
|---|---:|---:|---:|
| \(K_4\) | 64 | 11 | 65 |
| Triangular prism | 512 | 74 | 940 |
| Four-rim wheel | 256 | 51 | 576 |
| Five-rim wheel | 1,024 | 136 | 3,066 |
| Octahedron | 4,096 | 144 | 11,510 |
| \(K_2\) joined to \(P_4\) | 4,096 | 1,152 | 77,550 |

**Why this covers all lengths and all \(k\).** For fixed edge parities \(p_e\), I relaxed lengths to real variables \(L_e\ge2-p_e\), imposing \(L(C)\ge2k+3\) on every core cycle of odd parity. With palette mass \(2q+1\) and branch marginals \(q\), the endpoint constraint is that the mass of branch subsets \(S\) satisfying \(\mathbf1_{u\in S}\mathbin{\oplus}\mathbf1_{v\in S}\ne p_e\) is at most \(L_e\). Integer double description enumerated the homogenized relaxation’s extreme rays. Every finite vertex admitted \(q=k+\tfrac12\); every recession ray admitted the corresponding homogeneous lift. LP witnesses were rationalized and checked by integer arithmetic. Combining the ray certificates and scaling the resulting rational masses gives an actual multiple-palette coloring. The last two cores in the table are the only six-vertex planar triangulations; smaller simple planar cores embed in them, and added edges can be given paths of length at least \(2k+3\).

**Sharp example, not a counterexample.** In \(K_4\), replace two opposite edges by paths of length \(2k+1\), leaving the other four edges unchanged. Every odd cycle comes from a triangle using exactly one long path, so the odd girth is \(2k+3\). Unit weights give \(W=4k+4\) and \(M=2k+1\): the four short edges form \(K_{2,2}\), so chosen branch vertices lie on at most one long path. That path contributes at most \(k+1\) vertices and the other contributes at most \(k\) internal vertices, simultaneously attainable. Hence \(W/M\) matches the computed upper bound exactly, but the counterexample test gives \(kW-(2k+1)M=-1\) for **every** \(k\).

The subdivision hypothesis is therefore ruled out through six core vertices. This does not decide the conjecture for larger cores.
