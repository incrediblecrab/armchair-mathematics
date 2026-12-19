REPORT:
No counterexample occurs on any proper face of the six rank-ten block cones tested. The face search is exhaustive, with no bound on the block gaps. It supports the conjecture for these faces, not a proof in general.

Counting faces separately for each middle block order, the exact fiber-dimension census was:

| Middle block order | Dimension 0 | Dimension 1 | Dimension 2 | Dimension 3 |
|---|---:|---:|---:|---:|
| 2332 | 657 | 144 | 6 | 0 |
| 2323, 3232 (each) | 918 | 36 | 9 | 0 |
| 2233, 3223, 3322 (each) | 1,068 | 93 | 6 | 0 |

Each of the **42 dimension-two faces** had exactly one minimal generator for integral hives lying in the relative interior of both the face boundary and its fiber. All triangulation cells used to enumerate these generators had lattice index one. Exact LR tableau counts at the generators were **7 on 9 faces, 8 on 3, and 10 on 30**. Every other such interior hive is a generator plus a feasible integral hive; addition translates the entire generator fiber injectively. Thus a dimension-two fiber with \(C(1)=3\) has **no interior lattice point**. Ehrhart reciprocity gives \(C(-1)=0\), so polynomiality and \(C(0)=1,\ C(1)=3\) force \(C(M)=\binom{M+2}{2}\). In dimension one the same two base values force \(2M+1\).

The sharp minimum **7** has an independent tableau certificate. Take
\[
\lambda=(10^5),\qquad \mu=(13,13,9,9,4,4,4),\qquad
\nu=(18,18,14,14,10,10,7,7,4,4).
\]
In shape \(M\nu/M\mu\) with content \(M\lambda\), let \(u\) be the number of ones in row 3 minus \(2M\), and \(v\) the number of twos in row 4. Exact elimination of the tableau inequalities gives a bijection with integer pairs satisfying
\[
0\le u\le 2M,\qquad |u-M|\le v\le 2M.
\]
Hence \(C(M)=3M^2+3M+1\): this fiber contains an interior integral point at \(M=1\), but already has seven tableaux rather than three.
