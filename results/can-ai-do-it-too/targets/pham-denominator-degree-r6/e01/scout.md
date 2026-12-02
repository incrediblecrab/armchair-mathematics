**The length-28 necklace is a counterexample.** Let \(U=BWW\), \(V=BBWW\), \(A=UV\), and \(C=VU\). For \(P=AACC\), an exact denominator certificate is
\[
Q(x)H_P(x)\in\mathbb Z[x],\qquad
Q=(1-f)(1+f^2),\qquad f=(x^2+2x^3)(x^2+2x^3+3x^4).
\]
Thus the reduced denominator has degree at most \(21<28\). The cyclic black-run list \(12122121\) is not invariant under a shift by four runs, ruling out every proper period dividing eight. Hence \(P\) is primitive.

The pre-paper techniques that suffice are **Brandt’s staircase encoding** and the **first-return decomposition** from the classical transfer-matrix method, as in Stanley’s *Enumerative Combinatorics*, vol. 1. I do not know a pre-paper source for this particular necklace or cancellation; the certificate follows from applying those techniques as follows.

**Reverse-history count.** Write \(n=28k\). A recurrent root has rows \(n-i+b_i\), dropping a zero, where \(b_i\) are the bits of a rotation of \(P^k\), with black \(=1\). Applying \(\beta\) rotates the bits. At a partition of length \(\ell\), a reverse move chooses a row of size \(s\ge\ell-1\), increments every other row, and appends \(s-\ell+1\) ones. The resulting length is \(s\).

Consequently, if the original height chosen at step \(j\) is \(h\), the resulting length is \(h+j-1\), and the next original height must be at least \(h-2\). The first height must be at least \(\ell-1\ge n-2\). These bounds also show that at any fixed depth \(d\), for \(n>2d+2\), a newly created row cannot be chosen: after \(j\) moves it has size at most \(j\), while the minimum eligible size is at least \(n-j-2\).

Now enumerate legal height words by inserting heights in descending order. Copies of \(h\) can be inserted in runs after a chosen \(h+1\) or \(h+2\), or at the start if \(h\ge\ell-1\). Deleting all copies of \(h\) recovers a legal word, so this counts exactly: inserting \(t\) copies into \(q\) slots has weight \(x^t\binom{q+t-1}{t}\), with skipping always of weight one. Equal rows are indistinguishable.

**First-return certificate.** The multiplicity at height \(n-i\) is \(1-b_i+b_{i+1}\) in the interior of the staircase. Thus the \(WW\) transition at the end of each run \(B^aWW\) is a singleton preceded by a missing height. Below the initial insertion slot, skipping that singleton leaves two consecutive zero occupancies, so no lower height can be used. Choosing it leaves the fixed state \((0,1)\).

Starting in that state, let \(E\) count histories skipping the next such singleton and \(F\) count histories choosing it. The insertion rule gives
\[
\begin{array}{c|c|c|c}
\text{next block}&\text{multiplicities scanned}&E&F\\ \hline
U&2,0,1&1+x+x^2&u=x^2+2x^3\\
V&2,1,0,1&1+2x+3x^2+3x^3&v=x^2+2x^3+3x^4 .
\end{array}
\]
For example, after choosing \(i=0,1,2\) copies at the double height in \(V\), the following singleton has \(i+1\) slots. The final singleton has one slot precisely when that intervening singleton was chosen. This gives \(F_V=\sum_{i=0}^2(i+1)x^{i+2}\).

Both \(A\) and \(C\) therefore have return weight \(f=uv\), with stopping weights \(E_A=E_U+uE_V\) and \(E_C=E_V+vE_U\). At the aligned reset just before \(AACC\), the continuation series \(S\) satisfies
\[
(1-f^4)S=E_A+fE_A+f^2E_C+f^3E_C
        =(1+f)(E_A+f^2E_C).
\]
Hence \(QS=E_A+f^2E_C\) exactly. **This cancellation occurs before summing rotations.** From any rotated root, scan to the first aligned reset below the initial slot. That finite prefix either stops or reaches the same state \((0,1)\), so its full reverse-history series is \(L+RS\) for polynomials \(L,R\). Thus \(Q\) clears every root series. At depth \(d\), their sum counts each partition of level at most \(d\) once, since its \(d\)-th forward image is its unique root at that depth. Multiplication by \(1-x\) recovers the exact-level series, proving the claimed certificate for \(H_P\).

For the other proposed searches, two older techniques distinguish the mechanisms cleanly. The linear-representation method in Berstel and Reutenauer’s *Rational Series and Their Languages* lets one compare the principal parts of individual root series with those of their sum; a pole is lost only on summation if the individual principal parts are not all zero but sum to zero. For the two-run family, the ordinary polynomial Euclidean algorithm on \(E\) and \(1-F\) tests cancellation *before* summation. Neither search is needed for the degree-21 certificate.
