REPORT:

**Affine \(C_2\) has no counterexample to corrected lookup.** With \(J=\{a,c\}\), the exact search found the stronger result that \(q_w(x)=0\) forces \(q_w(z)=0\) throughout \([x,w]\). After removing maximality, that stronger result fails, but **every zero below a positive has a positive upward reflection neighbor**. Neither decision used a length or translation bound.

| Exact Presburger query | Finite-part triples tested | Nonempty |
|---|---:|---:|
| \(x,w\in M_{\{a,c\}}\), \(x\le z\le w\), \(q_w(x)=0<q_w(z)\) | 512 | 0 |
| Unrestricted \(x\le z\le w\), \(q_w(x)=0<q_w(z)\), no positive upward neighbor of \(x\) | 512 | 0 |

In the first query it suffices to take \(z\) maximal: replacing \(z\) by its coset maximum preserves its defect and keeps it in \([x,w]\). In the second query all reflection images were tested. Positive detecting edges actually occurred in **34 of the 64** unrestricted \((w,x)\) finite-part pairs.

**Reproducible degree certificate.** Write a window as \(f=[p,q,5-q,5-p]\), with finite part \((p\bmod 4,q\bmod 4)\) represented in \(\{1,2,3,4\}^2\). For \(y=(p,q)\), the four reflection families are \(f_0+4k\delta\) in the first two coordinates, with
\[
(f_0,\delta)=
((5-p,q),(1,0)),\quad ((p,5-q),(0,1)),\quad
((q,p),(1,-1)),\quad ((5-q,5-p),(1,1)).
\]
For each \(i,s\in\{1,\ldots,4\}\) and nonempty \(S\subseteq\{1,\ldots,4\}\), let \(H_w(i,s,|S|)\) be the sum of the \(|S|\) largest heights of \(w\) from the stated rank formula. Put
\[
C=H_w(i,s,|S|)-\sum_{r\in S}h_r(f_0;i,s),\qquad
b=\sum_{r\in S}\lambda_r\cdot\delta,\qquad
(\lambda_1,\ldots,\lambda_4)=((1,0),(0,1),(0,-1),(-1,0)).
\]
The rank test on that reflection line is exactly \(bk\le C\) for every row. A row with \(b=0>C\) makes the line empty; otherwise its integer endpoints are
\[
L=\max_{b<0}\lceil C/b\rceil,\qquad R=\min_{b>0}\lfloor C/b\rfloor.
\]
Summing \(\max(0,R-L+1)\) over the nonempty lines gives \(d_w(y)\). The search checked \(d_w(w)=\ell(w)\) on every unbounded top stratum. For each of the \(8^3\) choices of finite parts, it used exact integer-set emptiness; in the unrestricted query it first subtracted from the zero-source relation every \((w,x)\) admitting a positive reflection image \(y\) with \(x<y\le w\).

**Independent control.** Subword intervals and reduced-word deletions agreed with the rank test and all four reflection families on **43,701** \((w,y)\) pairs across all 364 tops through length 16. For a case where neighbor detection matters, take \(w=babcbab,\ x=a,\ z=ac\). The interval has 36 vertices and \(d_w(w)=d_w(x)=7<d_w(z)=8\). The complete upward-neighbor degree list at \(x\) is \(ab:7,\ ac:8,\ ba:7,\ abab:8,\ abcb:7,\ bcba:7\). Thus this is a failure of the stronger zero-propagation property, **not** of lookup.

The unrestricted result also rules out a corrected parabolic counterexample for any finite \(W_J\) in affine \(C_2\), by coset constancy of defect. It does not decide the statement in other affine types.
