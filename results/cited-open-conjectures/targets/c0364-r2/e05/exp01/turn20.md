REPORT:

**No counterexample found.** For rank seven with all genuine Horn inequalities strict, the computation rules out the dimension-two interior-hive mechanism and rules out \(L(1)=3\) in dimensions \(3\) through \(6\), without a bound on partition size.

| Fiber dimension | Exact result, up to boundary symmetries |
|---|---|
| 2 | On all 1,152 feasible patterns, every interior integer hive admits three distinct nonzero feasible integer moves. Thus \(L(1)=3\) implies no interior integer hive, and reciprocity gives \(L(M)=\binom{M+2}{2}\). |
| 3 and 4 | All 1,428 and 1,507 feasible patterns, respectively, force at least four integer hives. At dimension three, 1,332 patterns had only integral vertices; on the remaining 96, the fractional-vertex checks certified four hives. |
| 5 and 6 | All 1,556 dimension-five patterns were excluded. At dimension six, 1,376 patterns were excluded and the remaining four were strictly infeasible. |
| 14 and 15 | The integer-move sieve excluded every pattern. Dimensions 7–13 were only partially resolved. |

An explicit coefficient-three check was
\[
\lambda=(3,3,3,0,0,0,0),\quad \mu=(5,4,3,2,0,0,0),\quad \nu=(6,5,4,3,2,2,1).
\]
With the \(\lambda,\nu\) edges along \((k,0),(0,k)\), the free integer coordinates are \(x=h(1,3)-17\) and \(y=h(2,2)-16\). The reduced fiber is exactly \(0\le y\le x\le1\): its three integer hives are \((0,0),(1,0),(1,1)\). Stretching gives \(0\le y\le x\le M\), so this is the triangular branch, not a counterexample.

The bounded semigroup sieve also excluded **all 1,027,179** strict boundaries on the representative patterns of dimensions 4–15 with gap excess \(\sum_{g>0}(g-1)\le5\), where \(g\) ranges over adjacent-part gaps. Direct enumeration found four hives at 8,307 seeds; feasible translations accounted for the other 1,018,872 boundaries.

**The evidence favors the conjecture.** A remaining Horn-strict rank-seven counterexample would need dimension **7–13**, gap excess **at least 6**, and a vertex of denominator **at least 3**: the separate parity sieve excluded all 32,767 nonzero half-integral residue masks for a coefficient-three fiber. No such triple was identified.
