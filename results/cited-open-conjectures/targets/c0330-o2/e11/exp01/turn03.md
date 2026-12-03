REPORT:
**No counterexample survives for \(k=5,\ n-s=15\).** Here \(\operatorname{sat}(15,P_5)=12\), so an improvement requires \(E=e(\overline G)\ge94\). Under that assumption and the logged reduction \(\Delta(\overline G)\le11\), the exact omission tests force \(E\le92\), a contradiction.

| Omission distance | Exact rejection |
|---|---|
| 5 | Every repair of a core edge must omit exactly \(I\cup B\). All seven core edges would therefore have to delete to \(\overline{P_5}\) plus isolates. Among all 15 ways to restore one edge to a fixed such deletion, the maximum number of successful deletions was **4 of 7**. |
| 6 | All nine omission profiles passing the activity bound for a cross-edge repair had distance 5 from at least one anchor. |
| 9, 10 | The blocks require at least 69 and 80 cross edges, respectively. Exact integral-flow maxima without an edge having both cross-degrees at least 8 were 64 and 72. No repair profile survived for the forced edge. |
| 8 | Repairing the intersection of a full row and column left one profile, forcing eight nonisolated vertices where only five are allowed. |
| 7 | Only \((u,a,b,c)=(0,3,6,1)\) and its reversal survived the first repair. Both forced common-vertex degree deficits \((0,1,1)\) and zero cross holes. The two degree-ten vertices see every first omission; repairing a cross edge between those omissions then forces at least seven nonisolated vertices. |
| 4 | All 238 labeled common-vertex deficit and internal-edge configurations gave a witness repair. Its overlap with the anchor spanned at least **7** edges, against an allowance of **2**. |

Thus all repair omissions are within distance 3 of an anchor. The maximum charge per anchor vertex is \(17/2\), giving the conditional bound \(E\le7+10(17/2)=92<94\). **The hypothesis is verified:** together with the logged degree reduction and the paper’s upper bound, this gives \(\operatorname{sat}(s+15,K_s\vee P_5)=\binom{s}{2}+15s+12\) for \(s\ge4\). The bound of 92 is conditional on seeking an improvement; the equality construction has 93 complement edges. The general conjecture remains open.
