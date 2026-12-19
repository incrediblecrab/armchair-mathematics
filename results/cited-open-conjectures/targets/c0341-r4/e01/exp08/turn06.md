REPORT:

**No counterexample for any template of period \(p\le 8\), for any repetition count \(m\) with \(pm\ge7\).** Every eligible six-row quotient in this range admits a \((5:2)\)-coloring. Pulling it back to the cylinder gives five independent color classes that cover each vertex twice. Thus every nonnegative period weight vector satisfies \(5A\ge 2m\sum w\), ruling out the proposed certificate.

| Period \(p\) | Eligible labeled templates | Certified for every eligible cover |
|---:|---:|---:|
| 1–2 | 0 | — |
| 3 | 1,266 | \(\chi_f=7/3\) |
| 4 | 20,808 | \(\chi_f=7/3\) |
| 5 | 252,740 | \(\chi_f=7/3\) |
| 6 | 2,887,602 | \(\chi_f\le5/2\) |
| 7 | 33,503,904 | \(\chi_f\le5/2\) |
| 8 | 395,976,000 | \(\chi_f\le5/2\) |

The exhaustive upper bounds came from an exact row transfer. For each row type, I retained terminal coloring orbits reachable for **every** legal prefix ending in that type, by intersecting the extension sets over legal predecessor types. After six rows, the minimum retained counts for target \(C_5\) were respectively \(10,26,88,258,639,1740\) for \(p=3,\ldots,8\). All are positive, and \(i\mapsto\{2i,2i+1\}\pmod5\) converts each \(C_5\) map to a \((5:2)\)-coloring. For \(p=3,4,5\), target \(KG(7,3)\) gave minima \(2,8,12\), certifying \((7:3)\)-colorings. The required facial heptagon gives the matching lower bound: each color covers at most three of its seven vertices.

**Explicit check:** Take \(t=(0,1,62)\), \(m=3\). Number vertices within a period by \(12j+2r+h\), with \(h=0,1\) for left and right. Join each split pair, each right port to the next column’s left port, and port \(\operatorname{bit}_r(t_j)\) in row \(r\) to port \(1-\operatorname{bit}_{r+1}(t_j)\) in row \(r+1\). A \(C_7\) coloring, in vertex order by column, is `015634121010 | 235434121010 | 213432101010`. Give unit weight to the heptagon \((0,1,12,13,15,14,3)\) in each period and zero elsewhere. The 64-state max-plus transfer gave **\(A=9\)** for total weight **21**. The coloring and weights therefore certify \(\chi_f=7/3\) exactly.

The longer-period samples showed no upward trend: all 64 sampled quotients at each of \(p=9\) and \(p=11\) also admitted verified \((7:3)\)-colorings. This search direction looks unpromising, but periods above eight were not exhaustively ruled out, and the general conjecture remains unresolved.
