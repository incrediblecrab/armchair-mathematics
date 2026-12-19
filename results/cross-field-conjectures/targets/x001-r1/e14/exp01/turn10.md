REPORT:
The low-degree Gram-certificate hypothesis succeeds for all three nonjoint representatives. Two have exact certificates at bidegree \((2,1)\); the third has one at \((2,2)\). **None is a counterexample.** Using the vertex classification in the research log, this excludes the entire admissible ternary split-CHSH family, in every vector dimension. It does not settle Eq. (20) for arbitrary \(M\).

Here \(M=N/d\). Each six-digit string is one row of \(|N|\), in order; negate the lower-right \(3\times3\) block to recover \(N\). Tight pairs are counted among the 1,024 sign pairs with \(s_1=t_1=1\), using \(|s^TNt|=d\). In every row the exact maximum is \(d\), so \(\beta_C=1\).

| Orbit size | \(d\) | Rows of \(\lvert N\rvert\) | Tight pairs | Certified bidegree | Reduced PSD block sizes |
|---:|---:|---|---:|---|---|
| 432 | 18 | `210201 021120 102012 201021 120102 012210` | 52 | \((2,1)\) | 60, 60 |
| 1,728 | 12 | `101101 110110 011011 011020 101002 110200` | 64 | \((2,1)\) | 51, 51 |
| 5,184 | 10 | `200101 011110 001001 101011 110101 001100` | 76 | \((2,2)\) | 43, 43, 95, 85 |

**What was verified exactly.** For \(d=18,12\), the reconstruction in turn 6 matched all 2,176 monomial coefficients after setting the diagonals to one. For \(d=10\), the column permutation \((0,2,1,3,5,4)\) makes \(N\) symmetric. Turn 9 lifted the mixed-degree summand to \((2,2)\) using \(H_{00}=1\), added the \((2,2)\) summand with auxiliary indices \(\{0,1,4\}\), and averaged under party exchange. All 2,959 resulting monomial-orbit coefficients matched exactly. In each case the identity certified was
\[
1-\operatorname{tr}(GMHM^T)
=\langle S,G^{\otimes k}\otimes H^{\otimes l}\rangle,\qquad S\succeq0.
\]
Positivity was checked by integer arithmetic: from each rational reduced block \(X\), subtract a dyadic \(CC^T\) and verify that the remainder has positive diagonal strictly exceeding its off-diagonal absolute row sums. Thus no conclusion depends on a floating-point eigenvalue or solver tolerance.

Bidegree \((1,1)\) is **exactly impossible** for all three: the tight tensors \(s\otimes t\) have rank 36 modulo 1009, hence span the full 36-dimensional space over \(\mathbb R\). They would force \(S=0\), although the slack is positive at nontight sign pairs. For \(d=10\), the mixed-degree search did not yield a certificate; that is not an infeasibility result. The \((2,2)\) certificate suffices.
