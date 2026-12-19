REPORT:

**No counterexample exists in the proposed family for \(h=1,2,3\).** For every prime \(q\ge7\) and every \(b\notin\{0,1,2\}\pmod q\), the exact maximum is \(2^{4h-1}\), giving density \(2^{-|B|}\). This rules out the hypothesis, not counterexamples for other \(B\).

| Fibre size \(h\) | Exact maximum | Computed upper bound if the holes collectively occupy more than four rows |
|---:|---:|---:|
| 1 | 8 | 8 |
| 2 | 128 | 70 |
| 3 | 2048 | 526 |

If all holes lie in a fixed union \(R\) of four rows, a hole set \(H\subseteq R\) and its complement \(R\setminus H\) cannot both occur: the corresponding members intersect in just \((q-4)h=|B|-1\) points. This bounds the family by \(2^{4h-1}\). Equality is attained by taking every hole set \(H\subseteq D\); translation \(t=0\) witnesses every pair, including self-pairs.

For the last column, I translated a largest hole support to meet row zero and enumerated maximal cliques of compatible row supports. Each occupied support of size \(j\) contributes at most \((2^h-1)^j\) hole sets. The enumeration covers **all** primes: candidate rows lie in \(U=A-A\), and every translated block meeting \(U\) has all its rows in \(W=U-U\). The 33 formal expressions \(c+db\) in \(W\) produced 83 equality patterns. The largest absolute determinant of two expression differences was 32, so above 32 distinct rational collision slopes stay distinct modulo \(q\). Checking the primes through 32 and all slope patterns at \(q=47\) exhausted the cases.

There is a **noncanonical tie** at \((q,b,h)=(7,4,1)\): take \(B=\{0,3,5,6\}\) and all eight members whose complements have size at most one. In hole order \(\varnothing,\{0\},\ldots,\{6\}\), the lower-triangular rows below record an actual translation \(t\) for each of the 36 pairs. Each digit certifies \(H\cup K\subseteq\{1+t,2+t,4+t\}\pmod7\):

`0 / 33 / 060 / 0500 / 16611 / 030020 / 1341131 / 25452242`

Its density is \(8/128=1/16=2^{-|B|}\), not greater.
