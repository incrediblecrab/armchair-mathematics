REPORT:

**None of the six determinant-split graph–field classes of \(\mathrm{PSL}_3(4)\) is latin.** The classes exhaust all 40,320 projective matrices in the two requested sectors. In every class, two distinct columns in the row at \(A\) return \(A\) itself.

Here are the exact collision certificates for determinant \(2\). Digits encode \(\mathbb F_4=\{0,1,\omega,\omega^2\}\) in that order, with \(\omega^2=\omega+1\); slashes separate matrix rows. The colliding columns are \(A\) and \(C\). In each case \(\det t=1\), \([tAt^*]=[C]\ne[A]\), and \([C(A^*)^{-1}C^*]=[A]\).

| Row \(A\) | Second column \(C\) | Conjugator \(t\) | Order of \(A\theta\) | Class size | Distinct row outputs | Preimages of \(A\) |
|---|---|---|---:|---:|---:|---:|
| `001/010/200` | `100/020/001` | `101/010/302` | 6 | 3,360 | 2,109 | 6 |
| `001/100/020` | `001/300/030` | `001/100/010` | 6 | 6,720 | 4,475 | 3 |
| `001/010/201` | `001/010/202` | `100/010/101` | 12 | 10,080 | 7,056 | 2 |

Swapping `2` and `3` throughout \(A,C,t\) gives the three determinant-\(3\) certificates. The full rows in that sector were also computed and agreed entrywise under field squaring. The class sizes sum to \(20{,}160\) in each sector.

The inverse obstruction was unnecessary: every representative has a distinct commuting conjugate in its own class. **This family is ruled out before the coefficient search.** It supplies no counterexample to the finite latin augmentation conjecture.
