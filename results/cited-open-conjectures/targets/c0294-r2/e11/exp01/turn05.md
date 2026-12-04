REPORT:
**The score-below-24 hypothesis holds.** Every regular five-partite tournament with ten vertices per class has at least **146,700,000** distinct three-per-class selections containing a directed Hamilton cycle. Each such cycle is 3-balanced. This settles \((c,r,k)=(5,10,3)\) positively; it does not settle Conjecture 1.2 in general.

The exact polynomial enumeration covered all 55 sorted profiles. The unique maximizer was \((5,5,5,5)\), with \(M=329{,}820{,}000\). Thus
\[
15M=4{,}947{,}300{,}000 < 24\cdot120^4=4{,}976{,}640{,}000.
\]
The mean score is at most \(27485/1152\), so at least \(120^5-\lfloor15\cdot120M/24\rfloor=146{,}700{,}000\) selections have score strictly below 24.

Exactly three semidegree triples were not covered by the previous certificate. Hall-obstruction enumeration ruled out failure of a cycle factor in all three. The factor-exchange results were:

| \((\#m=2,\#m=3,\#m=4)\) | Cut reduction | Factor shapes proved UNSAT | Replayed RUP additions |
|---|---|---:|---:|
| \((1,1,0)\) | No cut assumption needed | 34 | 164,314 |
| \((0,1,5)\) | One cut type, sides \(5,8\) after two deletions | 34 | 1,247 |
| \((0,2,2)\) | One cut type, sides \(4,9\) after two deletions | 34 | 7,652 |

For the last two rows, Yeo’s connectivity criterion handles the 3-strong orientations. In every remaining case, a non-Hamiltonian factor minimizing the number of cycles and then maximizing the decreasing tuple of cycle lengths would forbid every improving exchange of at most four successor arcs. **All 102 such formulas were UNSAT.** The self-contained turn 4 block regenerates the proofs and replays all 173,213 additions, including the empty clauses. No orientation survived for Hamilton-cycle DP.

No counterexample emerged. For \((c,k)=(5,3)\), the remaining unrestricted gap in the research log is now \(11\le r\le28\).
