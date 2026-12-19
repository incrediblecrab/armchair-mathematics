REPORT:

**All six parameter pairs fail at \(n=25\).** Each proposed set \(Y_{r,k}\) gives two distinct transposition factorizations of the target \(g\) in its row. The last two columns give the exact number of factorizations, counting all 300 transpositions.

| \(r\) | Target \(g(x)\) | Transposition \(s\) | Transposition \(t\) | \(k=7\) | \(k=11\) |
|---:|---|---|---|---:|---:|
| 1 | \(4x+1\) | \((1\,4)\) | \((1\,3)\) | 4 | 6 |
| 2 | \(x\) | \((1\,4)\) | \((2\,3)\) | 4 | 6 |
| 3 | \(4x+3\) | \((1\,3)\) | \((3\,4)\) | 3 | 3 |

To rebuild each certificate, take the distinct centers \(sg\) and \(tg\), applying the swap first and the affine map second on \(\mathbb F_5[z]/(z^2-2)\). Direct evaluation of the defining sums over all 25 points gives **\((u,v)=(0,1)\) for both centers and both exponents** in each row. Both centers are therefore selected without the fallback, yet \(s(sg)=g=t(tg)\).

Coverage also fails for a single target common to all six cases: \(g_0(x)=(4+z)x\). For each parameter pair, exactly **zero** of the 300 centers \(t g_0\) pass the selection rule, including its fallback. These are all possible centers for that target because \(t^{-1}=t\). This rules out the proposed family, not an unrestricted tiling of \(S_{25}\); it gives no counterexample to the conjecture.
