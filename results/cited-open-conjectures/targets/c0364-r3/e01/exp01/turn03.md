REPORT:

No counterexample exists in the specified Pieri-addition family, at **any** stretch. Exactly 101 distinct augmented triples retain base coefficient 3. Every one has stretched coefficient \(\binom{M+2}{2}\) for all \(M\ge1\).

| Pieri additions | Distinct triples | Pruned: base \(>3\) | Base-3 survivors | Exact counts at \(M=1,2,3\) for every survivor |
|---|---:|---:|---:|---|
| 1 | 46 | 0 | 13 | \((3,6,10)\) |
| 2 | 967 | 876 | 88 | \((3,6,10)\) |

The all-stretch conclusion comes from **polytope equality**, not extrapolation. For each survivor \(X\), let \(P_X\) be its real polytope of LR tableau row counts, and let \(h\) be the sum of the added Pieri tableaux’s row-count vectors. Addition gives \(h+P_T\subseteq P_X\). For the reverse inclusion, I checked every seed inequality not already implied directly by the corresponding bound for \(X\): 49 bounds at depth one and 711 at depth two. Every bound had dual multipliers verified in exact integer arithmetic. Thus \(P_X=h+P_T\), and translation by \(Mh\) bijects the lattice points at every stretch.

For example, adding \(B(1,2,0)\) twice gives \(((6,3,2,1),(5,5),(8,6,5,2,1))\), with exact counts \((3,6,10)\). The hypothesis is ruled out for the prescribed search; the general conjecture remains undecided by this computation.
