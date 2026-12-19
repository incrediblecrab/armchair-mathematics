REPORT:

**No counterexample. Both proposed four-corner shortcuts are impossible:** the doubled channel they require already forces at least four positive base channels, contradicting \(H(1)=3\).

For the rank-eight packed shapes with \(A_1,B_1\le8\), strict proper Horn inequalities, minimum spread at least 3 and maximum spread at least 6, the exact screen gave:

| Middle block \(C\) | Triples screened | Exactly three positive channels | All three multiplicities one | \(H(2)\) in those cases |
|---|---:|---:|---:|---|
| \((1,1)\) | 2,718,236 | 4,064 | 0 | — |
| \((2)\) | 23,815,107 | 472,185 | 14,742 | 6 in every case |

All **14,742** row cases satisfy \(H(M)=\binom{M+2}{2}\) **at every scale**. They have 33 distinct patterns of equal adjacent boundary parts. For each pattern, exact linear certificates forced tight hive rhombi of rank 19 on the 21 internal coordinates. Thus the stretching polynomial has degree at most two, and \(H(0),H(1),H(2)=1,3,6\) determine it.

**Why the shortcuts fail even beyond width eight.** Let \(F\) be the four removable corners and \(y=\tau-\tfrac12\sum_{i\in F}e_i\). The domino shortcut makes \(y\) feasible as the midpoint of two successful disjoint removals; the row shortcut requires feasibility through its proposed doubled channel. Consider the six integral roundings obtained by removing one box at each of two corners in \(F\). All six are legal Pieri removals. A nontight Horn inequality at \(y\) has enough slack to survive every rounding. A tight one can exclude a rounding only if it selects exactly two marked indices, in which case it excludes just the complementary pair.

Two such tight selected pairs cannot overlap in exactly one index. Horn equality gives common reducing subspaces for a Hermitian realization \(X+Y\) with spectra \(A,B,y\). Their intersection also reduces \(X,Y\), so the trace of \(X+Y\) on it is integral. An overlap of one marked index would instead give half-integral trace, since the four marked eigenvalues are simple and are the only half-integral ones. Thus at most two roundings are excluded. At least four satisfy Horn and hence have positive LR coefficient.

**Reproducible control, not a counterexample:** take \(A=(3,1,1)\), \(C=(2)\), \(B=(3,3,1,1)\), and \(\tau=(5,5,3,2)\). In one-based row indices, the exhaustive base removal table is \((2,2):1,\ (2,3):1,\ (2,4):1,\ (3,4):0,\ (4,4):0\). At double scale exactly the six unordered sums of the three successful removals contribute, each once. The evidence supports KTT for the tested family; it does not decide the general conjecture.
