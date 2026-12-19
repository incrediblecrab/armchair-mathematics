REPORT:

Every additive row-and-column labeling of the specified 85-term table in \(C_9^5\) has \(N_{45}\ge 1\). Since \(D(C_9^5)=41\) and \(45+41-1=85\), this rules out the table as a counterexample at the conjectured threshold \(k=5\).

I encoded each selection by the five bridge usages \((x_{31},x_{34},x_{36},x_{42},x_{45})\), followed by the first row total and first two column totals of the \(2\times3\) core, all modulo nine. A Boolean subsequence DP on the 48 indexed core terms tested feasibility at the exact length \(45-\sum x_{\rm bridge}\). For the resulting feasible set \(M\), exactly **4,055** vectors \(v\in\mathbb F_3^8\) satisfied \(3v\in M\), but \(0\notin M\). Excluding every projective point where either sign was attainable left **149 points, 241 two-dimensional subspaces, and 21 three-dimensional subspaces**.

**None of the 21 had an avoiding lift.** In reduced row-echelon basis coordinates, 18 were eliminated at the single input \(a=(0,1,0)\), and the other three at \(a=(1,0,0)\): for each of the 243 possible outputs \(H(a)\), a feasible margin at \(a\) or \(-a\) forced a hit. Thus \(M\) misses zero rank-three direct summands. Every additive labeling has such a summand in its kernel, so every labeling admits an indexed 45-term zero sum. The unrestricted conjecture remains undecided by this computation.
