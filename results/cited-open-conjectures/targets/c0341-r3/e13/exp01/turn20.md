REPORT:

**No counterexample found.** At \(k=3\), the exact maximum separator gap is **zero** for every eligible profile on **52,071 of the 54,541** branching or disconnected icosahedral skeleton orbits tested or enumerated. This rules out the hypothesis for **every branching skeleton** with 5–8 unit edges and **every disconnected skeleton** with 7 or 8 unit edges.

| Unit edges | Branching orbits ruled out / total | Disconnected orbits of maximum degree 2 ruled out / total |
|---:|---:|---:|
| 5 | 286 / 286 | 18 / 863 |
| 6 | 1,901 / 1,901 | 958 / 2,583 |
| 7 | 8,688 / 8,688 | 5,253 / 5,253 |
| 8 | 27,890 / 27,890 | 7,077 / 7,077 |

Orbits are under icosahedral symmetry; connectivity ignores isolated terminals. I checked odd-girth eligibility by exact cycle constraints. Enumerating walks among the 35 three-subsets of \([7]\) verified that both private paths on edge \(e\) extend exactly when the terminal overlap satisfies \(3-p_e\le r_e\le4-p_e\).

Every branching case admitted an **unscaled \((7:3)\)-coloring**. For some disconnected cases, the certificate instead uses rational mixtures of colorings of eligible hull vertices. In either case the resulting mask masses total 7, have marginal 3 at each terminal, and attain an overlap vector inside the required box. Thus every proposed separator has gap at most zero; the zero separator attains it. In particular, even the most restrictive 567-mask stratum admitted unscaled colorings on **all 20,487,135,060 labeled eligible profiles**.

The hypothesis looks **unpromising but not exhausted**: 845 five-unit and 1,625 six-unit disconnected, nonbranching orbits lack an unconditional exclusion. None yielded a candidate counterexample. These results support the conjecture within the tested family, not a proof for planar graphs generally.
