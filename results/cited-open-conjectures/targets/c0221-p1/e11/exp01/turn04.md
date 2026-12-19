REPORT:

**\(H\) lifts for every \(n=6,\ldots,10\).** In multidegree \((\binom n2-5,1,1)\), the entire block alternating in the columns and under \(y\leftrightarrow z\) has nullity **2** both at \(q=0\) and over \(\mathbb Q(q)\). This rules out the proposed counterexample in all five cases, without settling Conjecture 1.1 elsewhere.

| \(n\) | Pencil rows × columns | Classical and formal rank | Classical pivot minor mod 1009 | Nonzero entries of \(CH\) |
|---:|---:|---:|---:|---:|
| 6 | 18 × 17 | 15 | 286 | 14 |
| 7 | 65 × 46 | 44 | 822 | 39 |
| 8 | 188 × 111 | 109 | 909 | 84 |
| 9 | 476 × 245 | 243 | 536 | 155 |
| 10 | 1098 × 508 | 506 | 140 | 258 |

The pencil \(A+qC\) uses divided-power coefficients at \(y_1z_2\), with \(a\le b\) on the marked columns and strictly increasing exponents on the unmarked columns. It includes every positive pure \(x\)-deletion and every \(x^kz\)-deletion, including \(k=0\). The \(x^ky\) equations follow by swapping marks; \(x^kyz\) deletions vanish because same-column marks are absent. Each deletion has weight \(1+qh\), with \(h\) the residual total degree of its column.

**Exact lift certificate.** For classical pivot rows \(R\) and columns \(P\), set \(T=-\iota_P A[R,P]^{-1}C[R,:]\), where \(\iota_P\) inserts zeros on free coordinates. Starting from two classical kernel vectors independent on the two free coordinates, I closed their span under \(T\) and verified \(ATv=-Cv\) over \(\mathbb Q\) on every resulting basis vector. Consequently \((A+qC)(I-qT)^{-1}v=0\) for each classical kernel vector \(v\), and the lift specializes to \(v\) at zero. In particular, although \(CH\ne0\) in every case, \(CH=-A(TH)\): no left-null vector detects a first-order obstruction, and the rational lift rules out a higher-order one.
