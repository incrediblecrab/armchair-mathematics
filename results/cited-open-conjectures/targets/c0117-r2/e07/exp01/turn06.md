REPORT:

**No counterexample.** The proposed bounds prove \(D=[x^d](P_{m-1}P_{n+1}-P_mP_n)\ge0\) for every \(n\ge m\ge2\) and \(d\ge3m-4\). Exact computation closes all 35 remaining \((m,d)\) gaps for \(2\le m\le10\). Together with the supplied low-degree certificate, this settles every degree for those \(m\), with no upper bound on \(n\). The full conjecture remains open.

**Branching certificate.** Write \(e_t(k)=[x^k](P_{t+1}-xP_t)\). Appending the maximum accounts for the subtracted \(p(t,k-1)\) permutations. Inserting it instead in any of the first \(k\) slots of a width-\(k\) permutation preserves width: the old subsequence survives, and any increasing subsequence using the maximum has length at most its slot number. Deleting the maximum recovers the source and slot, so \(e_t(k)\ge k\,p(t,k)\).

For a width-\(k\) shape \(\lambda\vdash t+1\), write \(f^\lambda=a_\lambda+b_\lambda\) by corner deletion, with \(a_\lambda=0\) if the top corner is not removable. Top-row addition bijects width-\((k-1)\) parents with children having a removable top corner, so \(\sum a_\lambda^2=p(t,k-1)\). Hence RSK gives
\[
e_t(k)=2\sum_\lambda f^\lambda b_\lambda-\sum_\lambda b_\lambda^2.
\]
For each width-\(k\) parent \(\mu\), upward branching gives \(\sum_{\lambda\succ\mu} f^\lambda=(t+1)f^\mu\), of which the top-row addition takes at least \(f^\mu\). Thus \(\sum f^\lambda b_\lambda\le t\,p(t,k)\). Adding a new bottom row gives distinct children with \(b_\lambda\ge f^\mu\), so \(\sum b_\lambda^2\ge p(t,k)\). This proves \(e_t(k)\le(2t-1)p(t,k)\), including zero off support; in particular the degree-\((t+1)\) terms cancel. Exact branching checks for \(1\le t\le36\) covered 99,132 parents and all 666 supported \((t,k)\).

Since the \(xP_{m-1}P_n\) terms cancel, each split \(i+j=d\) in \(D\) contributes at least
\[
\bigl(j-(2m-3)\bigr)p(m-1,i)p(n,j).
\]
On support \(i\le m-1\), so \(d\ge3m-4\) makes every split nonnegative.

**Exact gap computation.** For \(13\le d<3m-4\), put \(J=d-1\), \(c=(J-1)^2\), \(U_s=M_{s,J}\), \(V_s=M_{s,J-1}\), and \(W=c+m!-1\). Retaining the width-\(J\) long-side term gives \(D\ge U_{n+1}-U_n-WV_n\). The table gives the first \(N\ge m\) satisfying both \(U_{N+1}>cU_N\) and \(U_{N+1}-U_N\ge WV_N\), using exact Gessel determinant coefficients. Each cutoff was the same for every applicable \(m\).

| \(d\) | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(N\) | 393 | 504 | 633 | 784 | 956 | 1152 | 1372 | 1620 | 1895 | 2200 | 2535 | 2904 | 3306 |

Moment log-convexity makes \(U_{s+1}-U_s\) grow by a factor at least \(U_{N+1}/U_N>c\) thereafter, while \(V_{s+1}\le cV_s\). This certifies every \(n\ge N\). For \(m\le n<N\), exact convolution of \(p(s,k)=M_{s,k}-M_{s,k-1}\) gave **39,900 positive coefficients and 54 zeros**, all zeros at \(d\ge m+n\). The least positive difference was \(74-72=2\) at \((m,n,d)=(7,7,13)\). Any counterexample must therefore have **\(m\ge11\) and \(13\le d<3m-4\)**.
