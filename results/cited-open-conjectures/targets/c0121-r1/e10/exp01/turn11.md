REPORT: No counterexample. The proposed separation of allocation modes occurs, but it did not produce a midpoint deficit or a drop followed by a rise in any complete \(z=p_{0,7}\) row tested.

I exhaustively joined all \(132^2\) ordered pairs of octagon triangulations for crossing powers \((1,1,1),(2,1,1),(1,2,1),(1,1,2)\). Each of the local factors \(p_{1,3},p_{3,5},p_{5,7}\) and its reflection \(i\mapsto -i\bmod 14\) was independently absent or present. The Ptolemy computation covered **48,504,810,754 nonempty full rows**, counting occurrences across seeds and monomials. Of these, 22,113,776,882 received contributions from multiple allocations. Every row had interval support, and all **2,189,862,010 interior midpoint inequalities** passed.

**Closest mixed row in that exhaustive test.** Take the seed in the following coordinate order:
\[
(02,24,27,46,47,\ (0,8),(8,13),(10,12),(8,12),(8,10),\ z).
\]
For \(M=p_{1,13}p_{3,11}p_{5,9}^2p_{9,11}p_{7,9}\), fix the ten off-\(z\) exponents to \((-1,1,-1,-2,0,-2,-1,-2,1,-1)\). Direct 14-gon Ptolemy multiplication gives the entire row
\[
52+12z+z^2=(12+8z+z^2)+(40+4z),
\]
where the two contributions have allocations \((0,0,2)\) and \((0,1,1)\). Its midpoint ratio is \(12^2/(52\cdot1)=36/13>1\). This row **does** disprove real-rootedness of all such row polynomials—its discriminant is \(-64\)—but not log-concavity or unimodality.

**Why even widely separated peaks did not suffice.** Keep the same five right seed diagonals, replace the left five by \((17,27,37,46,47)\), and give all three crossing and all six local factors power \(n\). Fix the off-\(z\) exponents to \(n(0,-1,2,-2,-1,-2,0,-3,-1,1)\). At \(n=1\), three allocation rows peak at three different exponents, yet their full sum on \(q=-1,0,1\) is
\[
(2,8,0)+(2,11,12)+(4,3,0)=(8,22,12).
\]
At \(n=160\), the three extreme allocations peak at \(-50,39,-89\), respectively. Nevertheless, summing the Ptolemy allocation weights by Vandermonde gives the full row polynomial for **every** \(n\):
\[
\left(\sum_{h=0}^n
 \binom nh^2\binom{2n-h}{n}\binom{n+h}{n}\binom{2n}{h}z^h\right)
\left(\sum_{j=0}^n
 \binom nj\binom{2n}{j}\binom{n+j}{n}\binom{3n}{n-j}z^{-j}\right).
\]
Each factor has log-concave coefficients with interval support, so their convolution does too. Thus this separated-mode family cannot yield a counterexample on the specified row, however far apart the extreme modes move.

The evidence favors seed independence in the tested cases. The exhaustive counts concern the bridge direction and the stated powers; they do not settle arbitrary powers, other directions, or Conjecture 1.1(2) in general.
