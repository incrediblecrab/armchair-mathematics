REPORT:

No counterexample occurs in the four proposed \(G(3,4)\) blocks. For residue \((0,1,2,2)\), after imposing \(\sum_i x_i\partial_{y_i}=0\), the classical and formal kernel dimensions are **\(8,4,1,0\)**. Every surviving classical vector lifts to formal \(q\), not just to first order.

Pairs are ordered by the \(+1,-1\) eigenspaces of the column swap \((34)\).

| \(B\) | Bidegree | Unknowns | Rank at \(q=0\) and over \(\mathbb Q(q)\) | Nullity |
|---:|---:|---:|---:|---:|
| 3 | \((13,1)\) | \((27,23)\) | \((24,18)\) | \((3,5)\) |
| 4 | \((16,1)\) | \((48,42)\) | \((47,39)\) | \((1,3)\) |
| 5 | \((19,1)\) | \((78,69)\) | \((78,68)\) | \((0,1)\) |
| 6 | \((22,1)\) | \((118,106)\) | \((118,106)\) | \((0,0)\) |

**Exact certificate.** I eliminated \(c[u,2]\) using the highest-weight equation (\(u_2=1+3b_2\ne0\)), then stacked the stated pure and mixed equations for every \(1\le k\le B\). For each resulting pencil \(A+qC\), pivot minors of \(A\) of the tabulated ranks had determinants modulo \(1009\), in table order, of \((700,503),(466,33),(714,182),(1000,469)\). These certify the rank *lower* bounds.

For the matching upper bounds, let \(W=A[R,P]\) be the selected \(s\times s\) pivot minor and \(H\) the classical kernel basis obtained by solving its pivot equations with independent free coordinates. I checked \(AH=0\) exactly. With \(A_P=A[:,P]\), \(C_P=C[:,P]\), \(U=-W^{-1}(CH)[R,:]\), and \(T=-W^{-1}C[R,P]\), the exact residuals were
\[
CH+A_PU=0,\qquad (C_P+A_PT)T^jU=0\quad(0\le j<s).
\]
The first identity rules out the proposed first-order obstruction. By Cayley–Hamilton the second holds for every \(j\ge0\), so adding \(q(I-qT)^{-1}U\) in the pivot coordinates of \(H\) gives independent rational-function lifts with unchanged free coordinates.

Thus the proposed obstruction is ruled out throughout the specified range. The decrease to zero is a degree effect shared by both spaces; it is not a loss under deformation. Conjecture 1.1 remains undecided.
