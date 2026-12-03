REPORT:

**The level-class reduction holds for every \(h\ge1\). No counterexample was found.** For \(\mu=(8,8,1,1)\) and \(k=-2\), exactly 17 of the 58 six-row Schur coefficients are nonzero. They contain 949 positive degree coefficients, no internal zeros, and no negatives. This settles the six-row test, not Wilson’s conjecture in general.

**Level-class identity.** Write \(B_\mu=\sum_{(i,j)\in\mu}q^{j-1}t^{i-1}\), \(D_\mu=(1-q)(1-t)B_\mu-1\), and \(R_\mu(u)=\prod_{(i,j)\in\mu}(1-uq^{j-1}t^{i-1})\). Modified Macdonald evaluation reciprocity gives
\[
\frac{\widetilde H_\mu[1+uD_\tau]}{R_\mu(u)}
=\frac{\widetilde H_\tau[1+uD_\mu]}{R_\tau(u)}.
\]
At \(t=q^h\), the level multiset determines both \(D_\mu\) and \(R_\mu(u)\). The denominators are nonzero in \(\mathbb Q(q,u)\). Thus shapes in the same class have identical evaluations on \(1+uD_\tau\) for every \(\tau\).

These evaluations **still separate** degree-\(n\) symmetric functions. Fix \(N\ge n\) and pad each test partition \(\tau\) to \(N\) parts. After obtaining equality *as polynomials in \(u\)*, set \(u=t^{-N}\). Summing the rows of \(B_\tau\) gives
\[
1+t^{-N}D_\tau=(1-t^{-1})\sum_{i=1}^N t^{i-N}q^{\tau_i}.
\]
The tuples \((t^{i-N}q^{\tau_i})_{i=1}^N\) are Zariski dense over \(\mathbb Q(q)\): fix the tail and vary \(\tau_1\ge\tau_2\) through infinitely many integers, then repeat for each successive coordinate. Plethysm by \(1-t^{-1}\) multiplies \(p_r\) by the nonzero scalar \(1-t^{-r}\), and restriction to \(N\ge n\) variables is injective in degree \(n\). Hence the specialized \(\widetilde H_\mu\) are equal. By (1.4), so are the shifted Wilson functions \(W_{\mu,h}=q^{h\sum i\mu_i}J_\mu(X;q,q^{-h})/(q-1)^n\).

**Packing.** Index rows from zero and set \(E_i=hi+\mu_{i+1}\), padding with enough zero rows that the final endpoint is maximal. Sort the endpoints as \(F_0\le F_1\le\cdots\). Then \(F_i\ge hi\), since only indices \(j<i\) can have \(E_j<hi\). Also \(F_{i+1}-F_i\le h\): the original endpoint sequence has upward steps of at most \(h\), and on its way from its minimum to its final maximum it crosses every gap in the sorted list. Consequently \(\rho_{i+1}=F_i-hi\) is a partition with successive gaps at most \(h\).

Sorting preserves the levels because \((1-q)B_\mu(q,q^h)=\sum_i(q^{hi}-q^{E_i})\). In \(\rho\), the rows occupied on level \(d\) are precisely those with \(hi\le d<F_i\): the highest available positions on that level. Finally, if a cell in one-based row \(i\), column \(j\) has highest occupied row \(k\) in its column, then
\[
\operatorname{arm}=\rho_i-j<\rho_i-\rho_{k+1}
\le h(k-i+1)=h(\operatorname{leg}+1).
\]
Thus no factor in (1.1) vanishes on the packed representative.

**Exact six-row certificate.** The level counts at \(d=0,\ldots,9\) are \((1,1,2,2,3,2,3,2,1,1)\), giving \(\rho=(5,5,4,2,2)\). The shifts are \(q^{62}\) for \(\mu\) and \(q^{90}\) for \(\rho\). On \(\rho\), the multiplicities of \(b=2(\operatorname{leg}+1)-\operatorname{arm}\) for \(b=1,\ldots,7\) are \((2,4,3,5,2,1,1)\). Hence (1.1) gives the leading monomial coefficient \(q^{28}\prod_c[b_c]_q\).

To reproduce the remaining coefficients, take six variables, \(\delta=(5,4,3,2,1,0)\), and \(\Delta=\det(x_i^{\delta_j})\). With \(T_{a,i}\) replacing \(x_i\) by \(ax_i\), solve the first Macdonald eigen-equation in descending monomial order:
\[
q^{10}\sum_{i=1}^6 (T_{q^{-2},i}\Delta)(T_{q,i}W)
=\left(\sum_{i=1}^6 q^{\rho_i+2(i-1)}\right)\Delta W,\qquad \rho_6=0.
\]
No strictly dominated target has the same eigenvalue: equal eigenvalues require the same endpoint multiset, and its sorted order already minimizes every prefix sum. Extract \([s_\lambda]W=[x^{\lambda+\delta}]\Delta W\).

The table gives all 17 nonzero results. Put
\[
G=q^{18}[2]_q^5[3]_q^3[4]_q^4[5]_q^2[6]_q[7]_q.
\]
Each coefficient is \(Gq^aP(q)\), where \(P\) is palindromic of degree \(22-2a\). The last column lists its coefficients from degree zero **through the center**, so reflection recovers the full polynomial. The other 41 targets vanish by dominance.

| \(\lambda\) | \(a\) | Lower half of \(P\), including center |
|---|---:|---|
| \((5,5,4,2,1,1)\) | 9 | 1, 1, 2 |
| \((5,5,3,3,1,1)\) | 8 | 1, 2, 4, 4 |
| \((5,5,3,2,2,1)\) | 7 | 1, 4, 8, 12, 14 |
| \((5,5,2,2,2,2)\) | 6 | 1, 2, 6, 8, 13, 12 |
| \((5,4,4,3,1,1)\) | 7 | 1, 3, 7, 10, 12 |
| \((5,4,4,2,2,1)\) | 6 | 1, 4, 11, 20, 29, 32 |
| \((5,4,3,3,2,1)\) | 5 | 1, 5, 16, 35, 60, 81, 90 |
| \((5,4,3,2,2,2)\) | 4 | 1, 4, 14, 32, 62, 94, 123, 132 |
| \((5,3,3,3,3,1)\) | 4 | 1, 3, 10, 21, 40, 58, 76, 80 |
| \((5,3,3,3,2,2)\) | 3 | 1, 3, 12, 27, 59, 96, 144, 174, 192 |
| \((4,4,4,4,1,1)\) | 6 | 1, 2, 6, 8, 13, 12 |
| \((4,4,4,3,2,1)\) | 4 | 1, 5, 16, 38, 72, 111, 143, 155 |
| \((4,4,4,2,2,2)\) | 3 | 1, 3, 12, 26, 59, 93, 144, 169, 192 |
| \((4,4,3,3,3,1)\) | 3 | 1, 4, 14, 34, 71, 119, 174, 214, 232 |
| \((4,4,3,3,2,2)\) | 2 | 1, 4, 16, 41, 97, 178, 296, 406, 505, 530 |
| \((4,3,3,3,3,2)\) | 1 | 1, 4, 14, 36, 84, 161, 278, 412, 553, 649, 692 |
| \((3,3,3,3,3,3)\) | 0 | 1, 2, 8, 16, 39, 68, 123, 180, 259, 316, 373, 380 |

For example, \([q^{50}s_{(3^6)}]W_{(8,8,1,1),2}=53{,}217{,}115{,}940\).
