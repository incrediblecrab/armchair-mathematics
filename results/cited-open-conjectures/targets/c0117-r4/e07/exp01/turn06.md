REPORT:

No counterexample. The proposed growth bounds hold, and the split method certifies a larger region than \(t\ge 3m-4\): **every individual shifted split is nonnegative for \(t\ge 2m-2\), and the full coefficient is nonnegative for \(t\ge 2m-3\)**. One degree below the individual-split threshold, negative splits occur on an infinite diagonal family. They do not give negative coefficients.

**Exact experiment.** I computed \(h_j(s)=\sum_{\lambda\vdash s,\lambda_1=j}(f^\lambda)^2\) by Young branching through size 45, checking each row against \(s!\) and its first two widths against the Catalan number. Write
\[
Q_s(j)=h_j(s+1)-h_{j-1}(s).
\]
The 1,122 growth and boundary checks passed, including \(Q_s(1)=1\), \(Q_s(s)=2s-1\), and \(Q_s(s+1)=0\). For \(2\le m\le n\le44\), the region \(3m-4\le t\le m+n\) gave **7,799 positive full differences and 569 ties**. Immediately below it, the two split tests behaved differently:

| Degree | Triples tested | Some negative split using \(j h_j(n)\) | Some negative split using exact \(Q_n(j)\) | Full \(A<B\) |
|---|---:|---:|---:|---:|
| \(3m-5\) | 503 | 483 | 0 | 0 |
| \(3m-6\) | 523 | 503 | 42 | 0 |

For example, at \((m,n,t)=(3,3,4)\), even the **sum** of the lower estimates is \(-2\), yet the exact shifted splits are \(4,0\), and the direct products give \(A=22>B=18\).

**Why the growth certificate works.** Inserting the maximum in any of the first \(j\) slots preserves LIS \(j\); appending it to an LIS-\((j-1)\) permutation gives a disjoint contribution. Thus \(Q_s(j)\ge jh_j(s)\). For the upper bound, write \(f^\lambda=a+b\) according as the largest entry is in the first row or elsewhere. Over width-\(j\) shapes of size \(s+1\), \(\sum a^2=h_{j-1}(s)\). Upward branching, excluding the first-row extension, gives \(\sum f^\lambda b\le s h_j(s)\); the distinct bottom-row extensions give \(\sum b^2\ge h_j(s)\). Hence
\[
Q_s(j)=2\sum f^\lambda b-\sum b^2\le(2s-1)h_j(s).
\]
With zero extension outside support, the shifted terms cancel **exactly**:
\[
D=A-B=\sum_{i+j=t}\bigl(h_i(m-1)Q_n(j)-Q_{m-1}(i)h_j(n)\bigr).
\]
This handles terms supported on only one side of the original products.

**Sharper lower bound.** The improvement is \(Q_s(j)\ge(2j-1)h_j(s)\). Here is the certificate for all sizes. For a width-\(j\) shape \(\nu\) of size \(s\), put \(R_\nu=f^{\nu+\square_1}/f^\nu\), where the box extends the first row. Regrouping \(\sum b(f^\lambda+a)\) by predecessor gives \(Q_s(j)=\sum_\nu(f^\nu)^2g_\nu\), where
\[
g_\nu=s+1-R_\nu+
\begin{cases}
s/R_{\nu-\square_1}-1,&\text{if the first-row corner is removable},\\
0,&\text{otherwise}.
\end{cases}
\]
The hook formula gives \(R_\nu/(s+1)\le s/(s+j^2)\): balancing the column heights increases the first-row hook product \(\prod H/(H+1)\) by concavity of \(\log(H/(H+1))\), and the product at constant height \(s/j\) telescopes. Consequently \(g_\nu\ge(s+1)j^2/(s+j^2)\), enough when \(s(j-1)\ge2j^2\).

For \(j\ge2\) and \(s<2j\), the first-row corner is removable. Using the balanced **integer** column heights in both hook ratios, and writing \(d=2j-s\), gives
\[
g_\nu-(2j-1)\ \ge\
\frac{(s-j)((j+1)d-3)}{(j+2)(d+1)}\ge0.
\]
In the remaining interval \(2j\le s<2j^2/(j-1)\), the 28 pairs with \(2\le j\le10\) had minimum exact aggregate margin **1**, at \((s,j)=(4,2)\). For \(j\ge11\), write \(s=2j+e\), \(0\le e\le2\). The hook bound gives every shape \(g_\nu>2j-3\); a removable corner adds at least \((j-1)^2/(s-1)\ge4\). Pair each nonremovable \((j,j,\eta)\) injectively with \((j,j-1,\eta,1)\). The latter has no smaller dimension: from the common predecessor \((j,j-1,\eta)\), the two hook-formula dimension multipliers are respectively at most \(s/[2(j-e)]\) and at least \(s/5\). Thus the removable partner pays the entire deficit. Width 1 is equality. This proves the sharper bound, which is attained at \(s=j\).

**Where individual splits stop.** For \(t\ge2m-2\), every supported \(j\ge m-1\), so \(2j-1\ge2m-3\) certifies each split. At \(t=2m-3\), put \(k=m-2\). Only \((i,j)=(k+1,k)\) can fail. Pair it with \((k,k+1)\): using the exact upper differences \(Q_{k+1}(k+1)=2k+1\) and \(Q_{k+1}(k)=2k(k^2-1)\), their sum for \(k\ge2\) is at least
\[
k(k+2)h_{k+1}(n)-2h_k(n)>0.
\]
For the last inequality, tail branching gives \((n-k)h_k(n)\le(k+1)^2h_{k+1}(n)\): in the hook formula for \((k,\mu)\), the correction to \(\binom nk f^\mu\) increases when a tail box is deleted and the first row grows. This suffices for \(n\ge k+3\); at \(n=k+2\) the displayed margin is exactly \(2[k(k+1)(k+2)-1]\). For \(k=1\) the bound is \(2h_2(n)-2>0\).

On this line, **136 of 903** triples with \(3\le m\le n\le44\) had a negative exact split, but all 903 full differences were positive. The obstruction persists: for \(m=n=u+6,\ t=2m-3,\ u\ge0\), the hook formula over tails of size at most three gives
\[
E_{m-1,m-2}=-2u^3-28u^2-128u-189,\qquad
D=4u^4+64u^3+380u^2+996u+982.
\]

The hook bound also certifies asymmetric cases: with \(j_0=t-m+1>0\), it suffices that \((n+1)j_0^2\ge(2m-3)(n+j_0^2)\). For example, this proves every \(m=20,\ n\ge147,\ t\ge26\) case. Exact Gessel rows for \(m=20,\ 513\le n\le520,\ 22\le t\le29\) gave **64 strictly positive full differences**, despite negative exact splits at every tested \(t=22,23,24,25\). The evidence favors Conjecture 1.3; the remaining degrees are not settled by this certificate.
