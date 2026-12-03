REPORT:

No counterexample occurs in this family, for **any \(r\ge3\)**. The predicted signed graph identity holds, but its subtraction simplifies exactly to a single Schur-positive chromatic function. This settles the proposed family at \(k=-1\), not Wilson’s conjecture in general.

Let \(\rho\) have parts \(1,\ldots,r\) with extra copies of \(2,r\). Write \(n=|\rho|\), \(S=\sum_i i\rho_i\), \(A=\sum_i\binom{\rho_i}{2}\), and \(D=A+S-n\). Label \(\rho'\) in reading order. In the paper’s cell coordinates put \(a=(2,1)\), \(b=(2,2)\), \(c=(1,1)\). Take \(G\) as in the hypothesis, \(K=G+ac\), and **\(H=G-bc\)**. With \(X_E(t)\) weighting proper colorings by \(t^{\mathrm{inv}_E}\), the exact identity is
\[
\frac{q^S J_\rho(X;q,q^{-1})}{(q-1)^n}
=q^D\big((1+q)X_G(q^{-1})-qX_K(q^{-1})\big)
=\boxed{q^D X_H(q^{-1})}.
\]

**Derivation from HHL.** Simultaneous parameter inversion in (2.1) preserves the monic \(P_\rho\); applying (1.1) therefore rewrites the left side as \(q^A J_\rho(X;q^{-1},q)/(1-q)^n\). In (2.5), the triple statistic gives \(\mathrm{coinv}=S-n-\mathrm{inv}_{\rm attack}+\sum_{\rm desc}\mathrm{arm}\). For a fixed nonattacking unsigned filling, summing the signs and dividing by \((1-q)^n\) leaves the following vertical factors, according as the upper color is smaller, equal, or larger:
\[
1,\qquad [e]_q,\qquad q^{e-1},\qquad e=\mathrm{arm}-\mathrm{leg}.
\]
Indeed, at an equal pair the signed descent factor gives \((1-q^e)/(1-q)\). The row lengths of \(\rho'\), from the bottom, are \(r+2,r+1,r-1,r-2,\ldots,2\). Thus \(ac\) is the unique \(e=2\) pair; every other vertical pair has \(e=0\) or \(1\). This gives the first equality, including its shift.

**Why the subtraction cannot turn negative.** In \(H\), the consecutive labels \(a,b\) are adjacent and have identical neighbors outside \(\{a,b\}\). Neither reaches the bottom row; in the row above, column 1 reaches neither and every other column reaches both. Pair proper \(H\)-colorings by swapping the colors of \(a,b\). After removing their common weight, the two \(H\)-weights are \(1,t\). If the color of \(c\) equals either twin color, exactly one coloring survives in \(G\), with weight \(t\), and neither survives in \(K\). If it is distinct, let \(j\) be the number of twin colors greater than it. The \(K\)-weight sum is \(t^j(1+t)\), and the \(G\)-weight sum is \(1+t,2t,t(1+t)\) for \(j=0,1,2\), respectively. In every case,
\[
(1+t)X_G(t)=tX_H(t)+X_K(t).
\]
In reading order the right neighbors of each vertex of \(H\) form a consecutive interval with nondecreasing right endpoint, so \(H\) is a natural unit interval graph. Counting edges gives \(|E(H)|=D\). The Shareshian–Wachs tableau formula now gives Schur coefficients in \(\mathbb Z_{\ge0}[q]\) in the **original normalization**.

There is also a direct weight-preserving tableau injection. Number tableau rows from the top and put \(J(U)=\mathbf1_{\mathrm{row}_U(a)>\mathrm{row}_U(c)}\). Send a \(K\)-tableau \(T\) to \((T,J(T))\) unless \(a\) lies immediately below \(c\), the only way it can fail the \(G\)-tableau rule. In that case swap \(a,b\) to get \(U\) and send \(T\) to \((U,1-J(U))\). The twins are interchangeable in \(K\), and after the swap \(U\) is valid in \(G\). In the exceptional case \(b\) was either above both \(c,a\) or below both, since it is incomparable to both. Checking those two positions gives \(\mathrm{inv}_K(T)=\mathrm{inv}_G(U)+\mathrm{tag}\). The inverse swaps back exactly when the tag differs from \(J(U)\).

**Exact computational cross-check.** Independent coloring-to-Schur conversion and the packed recurrence agreed for every shape at \(r=3,4\). The tableau computation also matched all 56 shapes at \(r=3\) and six selected shapes at \(r=4\).

| \(r\) | \(D\) | Nonzero Schur shapes | Positive coefficients | Negative coefficients | Exact cancellations to zero with nonzero subtrahend |
|---:|---:|---:|---:|---:|---:|
| 3 | 25 | 14 | 242 | 0 | 6 |
| 4 | 46 | 56 | 1,540 | 0 | 24 |

Every surviving polynomial in these two ranks had gapless support and endpoints \(1\). In particular, at \(r=4\), \(\lambda=(3,3,2,1^8)\), original degree \(6\), the signed expression gives **\(1-1=0\)**, not a negative coefficient.
