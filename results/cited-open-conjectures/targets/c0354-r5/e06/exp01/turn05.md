REPORT:

**No slack‑9 counterexample exists.** For every \(p,q\ge1\) and \(n=p+q+9\), the exact anchor-conditioned bounds give
\[
2^n w(n,p,q)=M=2\max_{0\le i\le4}L(p+2i,i)L(q+8-2i,4-i).
\]
The product attains this bound. This settles the tested hypothesis, not the conjecture at larger slack.

| \((n,p,q)\) | No-anchor upper bound | Largest single-anchor upper bound | Attained product \(M\) |
|---|---:|---:|---:|
| \((13,2,2)\) | 968 | 967 | 968 |
| \((14,2,3)\) | 1299 | 1298 | 1300 |

**Two anchors.** Among the 1,398 self-compatible types, the ten anchors have prefix lengths \(0,\ldots,9\). Distinct anchors are compatible exactly when their lengths are consecutive, so three cannot occur. For lengths \(2u,2u+1\), the common neighborhood weighs exactly product \(P_u\), where \(P_i\) is the split-\(i\) product size. For lengths \(2u+1,2u+2\), put \(c=4-u,\ A=p+2u+1,\ B=q+2c-1\). Its weight is exactly
\[
N=L(A,u)L(B,c)+L(A,u+1)L(B,c-1).
\]
For all nine pairs, subtracting the enumerated neighborhood weight from the indicated formula gave zero in every bivariate Newton coefficient. Differences through order four in each variable suffice by the degree bound.

Pascal’s identity gives \(N>P_u\) only if \((p-1)L(B,c-1)>(u+1)\binom Bc\), and \(N>P_{u+1}\) only if \((q-1)L(A,u)>c\binom A{u+1}\). Since
\[
r\binom mr=\sum_{j=0}^{r-1}(m-2j)\binom mj,
\]
beating both would require \(c(p-1)>(u+1)q\) and \((u+1)(q-1)>cp\), which are incompatible.

**Zero or one anchor.** Assume \(p\le q\) by complementation. The exact total weight of all nonanchors, before imposing pair conflicts, is
\[
R(p,q)=512+260(p+q)+92\binom{p+q}{2}+20\binom{p+q}{3}.
\]
A single anchor weighs at most \(M/2\). The forward differences of \(\binom{q+8}{4}-R(q,q)\) at \(q=620\), in orders zero through four, are \((8002053,10101104,97230,468,1)\). Their positivity certifies \(R(p,q)<\binom{q+8}{4}\le M/2\) for **every \(q\ge620\)**.

For \(2\le p\le q\le619\), all **191,271 parameter pairs** were covered, with no unresolved case: 1,689 rectangles used total weight and 1,300 used integer conflict-clique covers. The \(p=1\) boundary follows directly from the paper’s (1.1) and Katona’s theorem, giving size \(2L(q+8,4)=M\).

**Cover replay.** The Turn 4 generator specifies the cover vectors deterministically. In scope order “no anchor, then prefix lengths \(0,\ldots,9\),” the certified rectangle counts were \((303,266,328,516,527,390,355,137,101,42,24)\). Each cover uses upper-corner weights and is compared, including the forced anchor, with the *lower*-corner product. After merging identical conflict neighborhoods, each term takes a greedy clique of mutually conflicting vertices with multiplicity equal to their minimum remaining weight. The verifier checked every conflict and recovered every vertex weight exactly. Of the 1,300 covers, 1,295 used mode 0, four used mode 2, and one used mode 39. That last certificate is the tight no-anchor case \((2,2)\): 742 terms of total cost **968**, SHA-256 `ef9244554f48f91440e3136604f2c0e3308492fdfbaa31b20cde174e899ec30c`.
