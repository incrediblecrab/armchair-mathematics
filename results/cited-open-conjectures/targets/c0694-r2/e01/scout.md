**None of the three hypotheses produces a counterexample.** The \(n=16\) orbit matrix has an all-even row, and every listed parameter at \(n=36\) and \(n=25\) has an explicit collision. These certificates rule out the proposed constructions, not an unrestricted tiling. I don’t know of a pre-paper construction that settles the conjecture.

**\(n=16\): an orbit obstruction.** The classical technique is Kramer–Mesner orbit-incidence reduction (1976); Biryukov, De Cannière, Braeken and Preneel’s *A Toolbox for Cryptanalysis: Linear and Affine Equivalence Algorithms* (2003) is relevant to computing the affine classes. Here one can reject the entire symmetry assumption without enumerating them. Take
\[
h(x_1,x_2,x_3,x_4)=(x_1+1,x_2+x_1,x_3,x_4)\in H.
\]
Its square flips \(x_2\), so \(h\) consists of four 4-cycles. Let \(g\) agree with \(h\) on the four points with \(x_3=x_4=0\) and fix all other points. Then \(g\) is odd and commutes with \(h\). For every \(H\)-double coset \(D\), conjugation by \(h\) preserves \(\{t: t\text{ is a transposition},\ tg\in D\}\), since \((tg)^h=t^hg\). No transposition is fixed: its support would have to be an \(h\)-invariant two-point set. Thus every orbit has size two or four, **every \(M[g,D]\) is even**, and this row cannot sum to one.

**\(n=36\): a Lehmer-checksum collision.** Lehmer’s inversion coordinates and the minimum-distance viewpoint of Blake, Cohen and Deza’s *Coding with permutations* (1979) give a short test. Take two messages obtained from the increasing word \(1,\ldots,34\): swap \(1,2\) in the first, and \(13,14\) in the second. Their only nonzero digits are respectively \(d_2=1\) and \(d_{14}=1\). Every listed \(r\) is a unit modulo \(630=2\cdot9\cdot5\cdot7\), and \(r^{12}=1\bmod 630\) by reduction modulo those four factors. Thus \(r^2\) and \(r^{14}\) select **the same slots**. Both messages are odd, so they also receive \(35,36\) in the same order. Undoing the single low-symbol swap in each encoded center gives the very same odd word: an explicit double coverage for all four parameters.

**\(n=25\): prime-subfield power sums.** The classical tools here are the multiplicative power sums in Lidl and Niederreiter’s *Finite Fields*. They let us construct collisions entirely from transpositions on \(\mathbb F_5\subset\mathbb F_{25}\). For \(\sigma=(a\,b)\) with \(a,b\in\mathbb F_5^\times\), the paper’s proposed statistics reduce to
\[
u=(a^r-b^r)(b-a),\qquad v=(a-b)\bigl((b-u)^k-(a-u)^k\bigr).
\]
Indeed, the identity-permutation contributions \(\sum_x x^{r+1}\) and \(\sum_x x(x-u)^k\) vanish over \(\mathbb F_{25}\), leaving only the two swapped terms. Both exponents \(k=7,11\) act as cubing on \(\mathbb F_5\). Substitution gives:

| \(r\) | \(\sigma\) | \(\tau\) | Common \((u,v)\) for both \(k\) |
|---|---|---|---|
| 1 | \((1\,4)\) | \((1\,3)\) | \((1,4)\) |
| 2 | \((1\,4)\) | \((2\,3)\) | \((0,1)\) |
| 3 | \((1\,3)\) | \((3\,4)\) | \((3,4)\) |

For each row set \(A(y)=v(y-u)\). In the paper’s left-to-right convention, the distinct centers \(\sigma A,\tau A\) both have normalized statistics \((0,v^{k+1})=(0,1)\), so both are selected without using the fallback. The duplicate product is exactly **\(\sigma(\sigma A)=A=\tau(\tau A)\)**. This rejects all six parameter pairs.
