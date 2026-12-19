REPORT:

**No counterexample for \(G(2,4)\).** All 684 parity–Schur blocks had the same rank at \(q=0\) and over \(\mathbb Q(q)\). Of these, 106 had a nonzero classical kernel. The priority search—mixed parity and \(\lambda_1\ge6\)—covered 236 blocks; all 32 nonzero kernels survived, with summed Schur multiplicity 112.

The order-six equations did add independent constraints, so the proposed mechanism was active. For parity \((0,0,1,1)\):

| \(\lambda\) | Columns | Classical rank through order 4 | Classical rank through order 6 | Full formal rank | Classical pivot determinant mod 1009 | Lift-closure dimension |
|---|---:|---:|---:|---:|---:|---:|
| \((7,1)\) | 40 | 31 | 33 | 33 | 48 | 25 |
| \((9,1)\) | 75 | 64 | 71 | 71 | 185 | 22 |
| \((11,1)\) | 126 | 113 | 125 | 125 | 491 | 7 |

**Exact certificate method.** On the hit side of (1.4), each residual highest-weight tableau \(F(X,Y)\) of positive even \(Y\)-degree supplied the row \(\sum_j(1+qh_j)F(X,X_j)\), with \(h_j=\deg_{X_j}F\). Straightening gave an integer pencil \(A+qC\). For each nonzero kernel, a pivot minor modulo 1009 gave the classical rank lower bound, and a rational kernel basis proved the matching upper bound. Solving on classical pivot rows with free coordinates zero defined \(T\). On the entire \(T\)-closure of \(\ker A\), the computation verified \(ATv=-Cv\) over \(\mathbb Q\). Thus \((I-qT)^{-1}\) lifts every classical kernel vector, preserving independence at zero. No formal-rank upper bound relied on sampled ranks.

An independent divided-monomial calculation also settled the flagged \((0,0,1,1)\) swap blocks. In \(++,+-,-+,--\) order, the exact classical and formal nullities were **\((1,2,2,5)\)** in multidegree \((5,5)\) and **\((0,1,1,2)\)** in \((6,6)\).

This exhausts **every row count \(\ell\)** for \(G(2,4)\): four columns allow only Schur types of length at most four, and the polarized suffix relations bound \(b_i\le i-1\) on classical quotient spanning monomials. Hence \(B>6\) has zero classical kernel and, by specialization, zero formal kernel. The common whole-module dimensions for \(\ell=1,2,3,4\) are \(384,\ 6562,\ 50381,\ 258456\). The rank-loss hypothesis is ruled out for this group; the general conjecture remains open.
