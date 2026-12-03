REPORT:

**No counterexample. The computation establishes \(g(D(21,q))=g(D(22,q))=26\) for every prime power \(q\ge4\).** The repeated-root construction attains the lower bound except in characteristic \(2\), characteristic \(7\), and the prime field \(\mathbb F_5\). Explicit circuits cover all three exceptions. The general conjecture remains open.

**Rational certificate.** At \(b=2\), the coefficients of \(c\) in ascending powers of \(z=Y-1\) are
\[
\left(1,\frac{11}{4},\frac{661}{64},\frac{9603}{512},
\frac{190185}{16384},-\frac{4758315}{131072}\right).
\]
To reproduce the half-word, start with \(A=(1-Y)^6\) and \(P=2Y^6-3c\). For \(j=13,\ldots,1\), at odd \(j\) set \(w_j=\operatorname{lc}(P)/\operatorname{lc}(A)\) and subtract \(w_jA\) from \(P\); at even \(j\) set \(w_j=\operatorname{lc}(A)/\operatorname{lc}(P)\) and subtract \(w_jYP\) from \(A\). All 13 letters were nonzero. Append the half-word in forward order, dividing its odd-indexed letters by \(h=3\) and multiplying its even-indexed letters by \(h\). Replaying (1) at both \(k=21,22\) restored the zero edge and visited **13 distinct vertices in each part**.

Factoring the reduced numerators and denominators of all 26 letters gave exactly these exceptional primes:
```text
2, 3, 5, 7, 17, 29, 31, 79, 89, 101, 149, 193, 271, 419,
1063, 1163, 2129, 3019, 5101, 146989, 144393569, 217624663,
4734260057, 10475139919, 168687945407
```
For every listed \(p>7\), equation (1) closed with \(b=1\), except that \(p=17\) used \(b=7\) and \(p=29,271\) used \(b=3\). These prime-field words also work in every extension.

**Small characteristics.** Symbolic peeling gave the following counts \(N_d\) of distinct excluded irreducible factors of degree \(d\) in the parameter \(b\). The number of legal parameters in \(\mathbb F_{p^e}\) is \(p^e-\sum_{d\mid e}dN_d\).

| \(p\) | \(d:N_d\) | Outcome |
|---|---|---|
| 3 | \(1:3,\ 2:1,\ 3:2,\ 4:2\) | 4 legal parameters in \(\mathbb F_9\); every larger extension has one |
| 5 | \(1:5,\ 2:2,\ 6:2,\ 13:4\) | None in \(\mathbb F_5\); 16 in \(\mathbb F_{25}\); every larger extension has one |

In characteristics \(2\) and \(7\), the generic peel failed at letters 12 and 11, respectively. These are failures of the construction, not girth obstructions:

- **Characteristic \(2\):** choose any \(a\notin\{0,1\}\). Repeat the half-word \((a,1,1,1)^3(a+1)\) twice, where the exponent denotes concatenation. Equation (1) closed identically over \(\mathbb F_2[a]\), and every specialized increment is nonzero.
- **Characteristic \(7\):** use half-word `3425125553124` with the forward tail rule above and \(h=2\).
- **\(\mathbb F_5\):** the unrestricted normalized census found **910 legal halves among 7,340 factorizations**, not zero. One full certificate is `3144333424144 | 4223414313332`, with the bar separating half and tail.

Both numeric certificates returned to the zero edge under (1) at \(k=21,22\), with 13 distinct vertices per part. Thus the hypothesis succeeds as a construction for the conjectured girth, not as a route to a counterexample at these parameters.
