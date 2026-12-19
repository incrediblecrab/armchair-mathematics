REPORT:

No counterexample occurs in this family. For the padded seed \(b\), I classified **all supports of the 105 rank-seven Pieri generators**, with arbitrary positive integer multiplicities on each support. Exactly **320,864,256 supports**, including the empty support, have \(H(1)=3\). Every one satisfies \(H(M)=\binom{M+2}{2}\) for all \(M\ge1\). Every other support has \(H(1)\ge4\). This rules out the translation hypothesis, not a counterexample elsewhere.

**Exact support criterion.** Write `pqj` for the generator with parameters \((p,q,j)\). A support has base coefficient three precisely when it is contained in
```text
111 140 151 161 171 241 311 320 331 341 342 353 363 373 410
421 443 511 555 565 575 611 655 665 666 676 711 755 766 777
```
and contains none of the six pairs
```text
140–311   140–353   140–363   140–373   320–443   341–665
```
Exact LR tableau enumeration found a fourth tableau for each of the 75 excluded singletons and six forbidden pairs. Adding the remaining Pieri arrays preserves those four distinct tableaux. The surviving support counts at sizes one, two, and three are \(30,429,3898\); the total over all sizes is \(2^{21}(2^4+1)3^2=320{,}864{,}256\).

**All-scale certificate.** Let \(x_{rk}\) count letter \(k\) in row \(r\), with one-based indices. Write the column and reading-word slacks as
\[
C_{rk}=\lambda_{r-1}-\lambda_r+\sum_{j<k}x_{r-1,j}-\sum_{j\le k}x_{rj},
\qquad
W_{rk}=\sum_{s<r}(x_{s,k-1}-x_{sk})-x_{rk}.
\]
Put
\[
F=x_{31}+C_{32}+W_{43}+C_{54}+W_{54}+W_{55},\quad
U=x_{61}+x_{62}+x_{63}+x_{65},\quad
V=2(x_{71}+x_{72}+x_{73}+x_{75})+x_{74}.
\]
On each surviving fiber, the exact normal relations give \(F+2U+V+x_{64}=0\) if `341` is absent, and \(F+U+V+x_{76}=0\) if `665` is absent. At least one applies. Its summands are nonnegative, so all vanish. Their normals have rank 13 in the 15 free row-count coordinates, confining the real fiber to the plane of the three translated seed tableaux. Three LR inequalities cut out exactly their triangle: use \(x_{21}\ge0\) if `140` is absent and \(C_{43}\ge0\) otherwise; \(x_{41}\ge0\) if `320` is absent and \(C_{52}\ge0\) otherwise; and \(W_{53}\ge0\) throughout. The same slacks stay tight on the same vertices under arbitrary generator repetitions.

After subtracting the Pieri translation, the three vertices project in coordinates \((x_{21},x_{41})\) to \((1,0),(0,1),(0,0)\). That unit minor certifies unimodularity, so the quadratic count follows at **every** stretch, not just the sampled scales.
