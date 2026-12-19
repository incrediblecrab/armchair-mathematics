REPORT:

**The order-16 three-block plant is ruled out before minimality: none of the four link patterns admits a strongly 3-connected completion with the prescribed degrees.** All four degree-only SAT instances were feasible. Adding just five necessary cut conditions made all four UNSAT, without imposing any arc-criticality condition.

Here is an exact certificate. Write \(P=\{p,q\}\). Strong 3-connectivity forces five arcs or arc sets to be present:

- \(L\to p\) and \(L\to q\): delete the head of the unique \(L\to M\) link and one pole. The only possible exit from \(L\) is to the surviving pole.
- \(p\to R\) and \(q\to R\): delete the tail of the unique \(M\to R\) link and one pole. The only possible entry into \(R\) is from the surviving pole.
- \(P\to M\): delete the two tails of the links entering \(M\), one in \(L\) and one in \(R\). Only a pole can then send an arc into \(M\).

The prescribed degrees on \(L\) sum to 19 incoming and 16 outgoing. Internal arcs cancel, and the two links between \(L\) and \(M\) contribute one in each direction. Thus \(|A(P,L)|=|A(L,P)|+3\ge5\). The poles must therefore send at least \(5+2+1=8\) arcs into \(L,R,M\), respectively. **Their total outdegree is only \(3+4=7\).**

The obstruction is sharp among these five conditions: in the first three patterns the four outer-block conditions alone were infeasible; with both middle heads and tails split, every proper subset of the five was feasible. No completion qualifies for a removable-arc count because none passes all 137 deletion checks. This excludes the plant, not the general \(k=3\) analogue.
