REPORT:

**The order-19 arm hypothesis is ruled out.** Among all 1,059,165 nonisomorphic connected rooted arms of order 19, exactly three lack \(L\), and all three contain \(R\). None can force hub imbalance at least four when combined with two other tested arms, even with repetition.

| Suppressed kernel | Rooted arms | \(L\) from a 3-edge-coloring | \(L\) by direct search | Lack \(L\), contain \(R\) | Neither |
|---|---:|---:|---:|---:|---:|
| Simple | 968,413 | 940,831 | 27,579 | 3 | 0 |
| One double edge | 90,752 | 78,956 | 11,796 | 0 | 0 |

For each of the three exceptions, an independent enumeration found **zero** valid \(O(-1)\) colorings among all \(\binom{18}{9}=48{,}620\) masks with a white port and nine black vertices. Each exception had verified witnesses for both \(O(+1)\) and \(S(-1)\).

With a black hub, use the \(R\) guarantee on \(k\) arms and \(L\) on the rest. Taking all ports opposite gives total imbalance \(D=2k-2\); using \(S(-1)\) on one \(R\) arm instead gives \(D=2k-4\) and uses only one same-color hub edge. Thus \(k=0,1,2,3\) guarantee target weights \(\{-2\},\{-2,0\},\{0,2\},\{2\}\), respectively. This covers **198,034,494,014,487,855 unordered triples** of order-19 arm types with repetition. All 35 representative triples formed from the three exceptions and the two known arms were also checked directly by measuring monochromatic component sizes. No counterexample was found; the general conjecture remains unresolved.
