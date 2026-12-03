REPORT:
**None of the four actions is a counterexample.** The exchange correction is largest at \(q=3\): it removes \(10{,}800\) of the \(32{,}688\) plane derangements in \(\mathrm{Sp}_4(3)\). Even after that correction, the proportion is \(19/45>89/325\), the smallest of the four.

| \(q\) | Unordered decompositions | Plane derangements \(D_1\) in \(\mathrm{Sp}_4(q)\) | Exchange-only fixers \(S\) in \(\mathrm{Sp}_4(q)\) | Projective derangements \((D_1-S)/2\) | Exact \(\delta\) |
|---:|---:|---:|---:|---:|---:|
| 3 | 45 | 32,688 | 10,800 | 10,944 | \(19/45\) |
| 5 | 325 | 5,560,800 | 1,248,000 | 2,156,400 | \(599/1300\) |
| 7 | 1,225 | 157,522,848 | 22,226,400 | 67,648,224 | \(14381/29400\) |
| 9 | 3,321 | 1,909,967,040 | 219,983,040 | 844,992,000 | \(1630/3321\) |

**Exact counting certificate.** Use the determinant alternating form on each summand of \(V=\mathbb F_q^2\perp\mathbb F_q^2\). The following list represents every unordered decomposition exactly once:
\[
T=\begin{pmatrix}aI_2&B\\ \operatorname{adj}(B)&-aI_2\end{pmatrix},
\qquad a\in\mathbb F_q,\quad B\in M_2(\mathbb F_q),\quad
a^2+\det B=1,\qquad T\sim -T.
\]
Indeed, \(T\) is the self-adjoint involution acting as \(+I\) on one plane and \(-I\) on its complement; changing the sign forgets their order. Let \(m(g)\) and \(e(g)\) count entries of this list satisfying \(gT=Tg\) and \(gT=-Tg\), respectively. Then \(g\) fixes \(2m(g)\) individual planes and exchanges the halves of \(e(g)\) decompositions.

The totals can be reproduced without an ambient class table. Set \(K=\mathrm{SL}_2(q)\), take one representative \(A\) of each \(K\)-class, and put \(p_A=|\{XAX^{-1}:X\in K\}|/|K|\). With \(N=q^4(q^2-1)(q^4-1)=|\mathrm{Sp}_4(q)|\), the two exact sums are
\[
\frac{D_1}{N}
=1-\sum_{A,B}\frac{p_Ap_B}{2m(\operatorname{diag}(A,B))},
\qquad
\frac{S}{N}
=\sum_{A:\,m(w_A)=0}\frac{p_A}{2e(w_A)},
\qquad
w_A=\begin{pmatrix}0&I_2\\ A&0\end{pmatrix}.
\]
The first sum counts elements in the stabilizer \(K\times K\) of one plane, weighting each by the reciprocal of its number of fixed planes. For the second, half the unordered-decomposition stabilizer exchanges its halves; each such block matrix is conjugate to \(w_A\), with \(A\) the product of its two off-diagonal blocks. Restricting to \(m(w_A)=0\) counts **only** the fixers missed by the plane test. In increasing order of \(q\), their exact masses \(S/N\) are \(5/24,\ 2/15,\ 9/112,\ 23/360\).

Central scalars fix every decomposition, so passing to the projective group halves both the derangement count and the group order. The proportions increase across the four tested parameters; this rules out the stated hypothesis, not a counterexample in another action.
