REPORT:

**No counterexample.** The exact computation closed all \(3^{21}-1=10{,}460{,}353{,}202\) nonzero rank-eight residue masks, with no boundary-size cutoff. Every integral partition boundary admitting a hive vertex of **exact denominator three** has at least four integral hives. This closes that route to a KTT counterexample; it does not settle other denominators or ranks.

Write the vertex as \(Y+r/3\), with \(Y\) integral and \(r\) zero on the boundary. The search either ruled out a vertex by tight-rhombus rank or incompatible slack constraints, or found four distinct integral, zero-boundary offsets \(x_j\). For a branch with \(R(3Y+r)\ge b\), the exact check was
\[
(b-Rr)/3+Rx_j\ge0.
\]
It certifies \(Y+x_j\) as a hive for **every** lift in that branch. The independently tallied support sizes 11–16 accounted for \(8{,}610{,}136{,}064\) masks, with zero unresolved; the other support sizes accounted for the remaining \(1{,}850{,}217{,}138\).

**Smallest control by outer size:** \(\lambda=\mu=(3,2,2,1)\), \(\nu=(4,4,3,2,2,1)\), so \(|\nu|=16\). Its exhaustive base count is **5**, not 3. The five LR tableaux of \(\nu/\lambda\), with slashes separating rows, are `1/12/2/1/33/4`, `1/12/2/3/14/3`, `1/12/3/1/24/3`, `1/12/3/2/13/4`, and `1/12/3/2/14/3`.

To rebuild the vertex \(h\), set \(h(0,0)=0\) and use the zero-padded \(\lambda,\mu,\nu\) as boundary increments along \((0,0)\to(8,0)\), \((8,0)\to(0,8)\), and \((0,0)\to(0,8)\), respectively. In lexicographic interior order, \(3h\) is
\[
(21,31,39,45,48,48,27,35,43,48,48,31,39,45,48,33,39,45,33,39,33).
\]
All 84 rhombus slacks are nonnegative. Ordering rhombi by their lexicographically sorted obtuse-endpoint pairs, the zero-based tight rows `0,6,9,11,12,16,20,22,24,27,34,37,43,55,56,57,63,66,69,73,76` have interior determinant \(3\). This certifies a vertex, and the numerator \(31\) certifies exact denominator three. An independent size-ordered tableau search found no such vertex in any of the **2,083,216** reduced base-three fibers through outer size 27.
