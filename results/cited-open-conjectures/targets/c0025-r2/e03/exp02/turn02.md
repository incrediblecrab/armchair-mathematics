REPORT:

**None of the five affine-structure actions is a counterexample.** The benchmark \(A_8/\operatorname{AGL}_3(2)\) gives \(5{,}824/20{,}160=13/45\). Among the five new cases, the minimum occurs at \(n=16\):
\[
\delta=\frac{369017912027}{523069747200}>\frac{89}{325},
\qquad 325D-89|A_{16}|=1{,}467{,}552{,}278{,}159{,}500.
\]
Thus all five proportions exceed \(0.70\). This rules out the tested actions, not a counterexample elsewhere.

Here \(n=p^d\) is the number of vectors, but the action tested is **\(A_n\) on the cosets of \(H=\operatorname{AGL}_d(p)\cap A_n\)**. Each row gives the exact proportion as \(D/(n!/2)\).

| \(n\) | \(H\)-classes | \(A_n\)-classes meeting \(H\) | Derangements \(D\) | Split types meeting \(H\) |
|---:|---:|---:|---:|---|
| 8 | 11 | 9 | 5,824 | \((1,7)\): both |
| 9 | 10 | 6 | 133,314 | None |
| 16 | 25 | 20 | 7,380,358,240,540 | \((1,15)\): both |
| 25 | 22 | 12 | 7,482,096,824,153,520,066,619,120 | None |
| 27 | 22 | 12 | 5,395,208,056,335,762,249,133,346,874 | None |
| 32 | 52 | 31 | 115,552,081,227,149,462,778,912,685,608,696,028 | \((1,31)\): both; \((1,3,7,21)\): even half only |

A permutation fixes a coset exactly when its \(A_n\)-class meets \(H\). I enumerated affine class representatives using rational canonical forms for the linear part \(A\) and centralizer orbits on \(V/(I-A)V\) for the translation part. For each unmarked even cycle type \(\lambda\), I counted \(n!/z_\lambda\) elements, or \(n!/(2z_\lambda)\) per missed split half, where \(z_\lambda=\prod_i i^{m_i}m_i!\).

**The missed half at \(n=32\) is explicit.** Label \(v=(v_0,\ldots,v_4)\) by \(\sum_i2^iv_i\). For \(c=(0)(1\,2\,3)(4\,5\,\ldots\,10)(11\,12\,\ldots\,31)\), the parity-of-conjugator computation marks the \(A_{32}\)-class of \(c\) and misses the class of \((0\,1)c(0\,1)\). Every split type not listed in its row misses in both halves.
