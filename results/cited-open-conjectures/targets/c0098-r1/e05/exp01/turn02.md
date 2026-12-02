REPORT:

No counterexample exists at \(p=19\) with richest-line size \(k=3,4,\) or \(5\). The exact search exhausted 455,444 normalized planar cores. None extended to 19 points with at most 19 directions. Together with the reductions for other line sizes in the research log, this verifies the conjectured lower bound of **20 directions at \(p=19\)**, not at arbitrary primes.

| \(k\) | Axial classes | Marked cores by size \(m\) | Core orbit representatives | Enough \(Q\)'s after overlap test | Enough after including \(e_3Q\) | Backtrack nodes | 19-point survivors |
|---:|---:|---|---:|---:|---:|---:|---:|
| 3 | 4 | 7: 332,096; 8: 102,780; 9: 7,952 | 74,462 | 351 | 183 | 188 | 0 |
| 4 | 14 | 9: 12,590; 10: 21 | 1,768 | 0 | 0 | 0 | 0 |
| 5 | 36 | 10: 5 | 1 | 0 | 0 | 0 | 0 |

For \(Q=(q,z)\ne e_3\) with \(z\ne0\), the overlap \(\lvert(-T)\cap((q-T)/z)\rvert\) was counted exactly as the number of ordered pairs \((t,u)\in T^2\) satisfying \(q=t-zu\). A core needed at least \(18-m\) further points passing the union bound. **Only \(k=3\) reached backtracking**; there, every addition included the directions to all previously chosen points. For \(k=5\), all five marked cores had axial set \(\{0,1,3,12,14\}\), formed one orbit, and admitted **no** further \(Q\) even before testing \(e_3Q\).
