REPORT:

**No counterexample.** For every ten-point \(D\) in \(\mathbb Z/21\) or \(\mathbb Z/23\), the exact maximum is **1,024 holes**, with no symmetry restriction on the family. For \(B=G\setminus D\), the maximum densities are therefore \(2^{-11}\) and \(2^{-13}\), respectively: exactly \(2^{-|B|}\). The proposed route to a strict win is ruled out in both orders, not in general.

The census covered every affine class. The last five columns give the largest minimum-anchor pool for each maximum nonzero overlap \(r=\max_{h\ne0}|D\cap(D+h)|\).

| Order | Labelled \(D\) | Affine classes | \(r=5\) | \(r=6\) | \(r=7\) | \(r=8\) | \(r=9\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 21 | 352,716 | 1,464 | 281 | 508 | 630 | **1,036** | 778 |
| 23 | 1,144,066 | 2,282 | 281 | 409 | 588 | 772 | 768 |

For a hole \(X\), let \(W(X)=\{t:X\subseteq D+t\}\). Two holes are compatible exactly when their witness sets meet. If \(X\) has minimum witness count \(m\) in a family, every member \(Y\) satisfies \(W(Y)\cap W(X)\ne\varnothing\) and \(|W(Y)|\ge m\). The table counts these pools for \(m\ge3\), reducing only the choice of anchor by translation. For \(m=1\) the family lies in one block. For \(m=2\), with blocks \(A,A'\) and \(C=A\cap A'\), pair their exclusive holes by complementing the \(C\)-part and bijecting the exclusive coordinates. Each paired union contains \(C\), hence the anchor, but fits neither witness. This bounds the family by \(|2^A|=1,024\). The principal family \(2^D\) always attains that bound.

**The sole oversized pool is an exact tie.** In \(\mathbb Z/21\), take \(H=\{0,3,\ldots,18\}\), \(R=1+H\), and \(D=H\cup\{1,4,10\}\). The anchor \(\{0,10\}\) has witnesses \(\{0,6,9\}\). Its pool contains the downward closure of the seven maximal holes \(H\cup\{r\}\), \(r\in R\), of size \(2^7(1+7)=1,024\). Every pair of maxima, diagonals included, fits a block: the \(H\)-translates of \(\{1,4,10\}\) cover every pair in \(R\), since the differences of \(\{0,1,3\}\) exhaust \(\mathbb Z/7\).

The pool’s **12 extras** are the three pairs and the triple from each of the lines \(\{1,4,10\},\{7,10,16\},\{10,13,19\}\). For those lines respectively take \(q=7,13,1\). Match each line’s three pairs in lexicographic order, then its triple, to \(\{0,q\},\{3,q\},\{6,q\},\{9,q\}\), respectively. Directly checking all 21 translates gives no block containing either hole-pair’s union in any of these 12 matches. The matches have distinct endpoints, so at least 12 holes must be discarded: **\(1,036-12=1,024\)**.
