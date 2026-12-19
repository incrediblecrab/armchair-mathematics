REPORT:

**No counterexample: every automorphism \(M\) of \(G=C_2\oplus C_{32}^3\) satisfies \(N_{96}(A\cdot M(A))\ge 321\,651\,628\,917\,147\,339\,817\,500\).** Thus the two-basis-atom hypothesis is ruled out at the conjectured threshold \(96+D(G)-1=190\). This does not settle the conjecture for unrestricted sequences.

| Slice tested | Restrictions tested | Without a witness | Minimum positive indexed slice count |
|---|---:|---:|---:|
| \(x=(0,8z)\), \(z\in C_4^3\) | 14,336 | 120 | 47,812,587,645,482,833,250,390,625 |
| \(x=(0,4z)\), \(z\in C_8^3\) | 61,440 | 576 | 321,651,628,917,147,339,817,500 |
| \(x=(1,4z)\), \(z\in C_8^3\) | 4,608 | **0** | 145,287,846,436,501,920,645,550,952,500 |

The search covers every \(M\): permuting the three long input coordinates preserves \(A\), leaving 28 unordered binary column bases. Each has \(2^9=512\) lifts modulo four; each of the 120 survivors has 512 lifts modulo eight. All eight binary offsets \(c\) were tested for each of the final 576 matrices.

The certificate counts indexed exchanges. For \(U,V\mid A\) with \(\sigma(U)=x\), \(\sigma(V)=Mx\), and \(|V|=|U|+1\), removing \(M(U)\) from the zero-sum atom \(M(A)\) and adding \(V\) gives exactly 96 terms of sum zero. At \(x=(i,hz)\), fixing whether the diagonal term is used (\(a=1\)) or omitted (\(a=0\)) gives exactly \(\prod_{j=1}^3\binom{31}{(hz_j-a)\bmod 32}\) indexed choices; the short-coordinate choice is forced. Distinct exchange pairs give distinct indexed subsequences because the omitted positions in \(M(A)\) and the selected positions in \(A\) recover the pair. Every full \(M\) therefore inherits a positive count from at least one row. The displayed uniform bound is the smallest positive row minimum, not a claimed minimum of the full coefficient.
