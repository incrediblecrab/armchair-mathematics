REPORT:

The rotation hypothesis is confirmed. **\(D(67,13)\) and \(D(68,13)\) have girth 72; \(D(43,17)\) and \(D(44,17)\) have girth 48.** These are exact instances of Conjecture 1, not counterexamples. The general conjecture remains unresolved.

| \(q\) | \((d,b,c)\) | Ordered product \(\prod_i T_1(Z_i)\) | Perfect-matching products (odd, even) | Half-product \(A-D\) |
|---|---|---|---|---|
| 13 | \((12,-1,8)\) | \(\begin{pmatrix}11&5\\12&3\end{pmatrix}\) | \(12,1\) | \(-X^{36}\) |
| 17 | \((8,1,11)\) | \(\begin{pmatrix}11&12\\12&7\end{pmatrix}\) | \(4,13\) | \(13X^{24}\) |

**Certificate.** In each row, concatenate the triples \(2^j(1,b,c)\) for \(j=0,\ldots,d-1\) to form \(Z\) of length \(n=3d\), working modulo \(q\). Rotation by three positions multiplies every weight by \(2\), so the cyclic \(s\)-edge matching sum satisfies \(S_s=2^sS_s\). Since \(2\) has order \(d\), only \(S_d\) can survive for \(1\le s\le n/2\). Both displayed matrices have trace \(1\) in their fields, so \(1+S_d=1\). Thus the full trace polynomial is \(X^n\) in both cases; no parameter search is needed.

Set \(w_1=1\) and \(w_{i+1}=(Z_iw_i)^{-1}\) for \(1\le i<n\). The negative wrap \(Z_n=-(w_nw_1)^{-1}\) equals \(4\) modulo 13 and \(14\) modulo 17. The complete increment word is \((w_1,\ldots,w_n,-w_1,\ldots,-w_n)\), **without reversing the second half**.

Starting at the zero edge, replaying this word by alternately incrementing \(l_0\) and \(r_0\) and solving (1) returned **both endpoints to zero** in all four dimensions. Every cyclic adjacency, including the closing edge, satisfied (1). The replay had 36 distinct vertices in each part for \(k=67,68\), and 24 in each part for \(k=43,44\). These simple cycles attain the paper’s lower bound \(g_k\), proving the stated girths.
