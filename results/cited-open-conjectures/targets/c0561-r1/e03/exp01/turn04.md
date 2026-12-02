REPORT:

**The seven-coordinate hypothesis holds with the sharp bound \(D\ge 0\), stronger than \(D\ge-13\).** Thus no size-211 counterexample exists at \((n,d)=(10,4)\). In fact, the same computation settles Conjecture 1.1 for \(d=4\) and every \(n\ge8\).

| Seven-coordinate case | Labeled families covered | Minimum \(D\) | Families with \(D\le-14\) |
|---|---:|---:|---:|
| Fixed singleton member \(\{7\}\) | 7,828,353 | 0 | 0 |
| Fixed pair member \(\{6,7\}\) | 19,032,919,895 | 0 | 0 |
| All members in ranks 3 and 4 | 1,814,624,809,158 | 0 | 0 |

**The infeasibility certificates are replayable exhaustive enumerations, not SAT proof logs.** The trace variables were eliminated exactly: for fixed member bits, the minimum feasible \(z_S\) is 1 precisely when all \(2^{|S|}\) intersections occur. For the two pins, splitting on coordinates 6 and 7 left five-coordinate antichain sections. Quotienting by simultaneous permutations of those five coordinates gave 82,485 singleton-pin cases and 205,508,525 pair-pin cases. Each pin had exactly two labeled minimizers: the family consisting only of the pin, and its complete layer.

The ranks-3,4 computation also tested the stronger threshold \(D<0\). It split on coordinate 7 and used 7,571 unmarked-section representatives. With \(r\) candidate members left, every completion has deficit at least \(D_{\rm current}-105r\), since adding a member cannot destroy a shattered set. Pruning by that bound and evaluating 702,696,440 remaining leaves found no negative deficit. These cases are exhaustive: complementation and relabeling take any rank-5 or rank-6 member to one of the pins; a rank-0 or rank-7 member forces a one-member family.

**Consequence for the conjecture.** Here \(D=105\delta_7\) exactly. For \(d=4\), averaging the paper’s inequality (1) over orderings of any fixed seven-set \(J\) gives
\[
0\le \frac1{105}\sum_{U\subseteq[n]\setminus J}D(\mathcal F_{J,U})
\le \binom n4-|\mathcal F|.
\]
The left inequality holds because every fiber is Sperner. This excludes a counterexample for all \(d=4\) parameters, not for arbitrary \(d\).
