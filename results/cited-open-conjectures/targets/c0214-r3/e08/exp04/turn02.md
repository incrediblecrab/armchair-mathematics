REPORT:

**Both predictions held, and none of the five shapes is a counterexample.** Every nonconstant coefficient of the full filling polynomial \(F(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\) was strictly positive. The negative coefficients below belong to individual omitted-base classes, not to \(F\).

For \(\lambda=(11,8,6,4+e,3,2,1)\) and \(\mu=(7,5,m)\), the three singleton slopes are listed in base order with common denominator \(12{,}252{,}240\). The no-omission slope was \(1/1320\) throughout; every class omitting two or three bases had order exactly two at zero.

| \(m\) | \(e\) | Degree of \(F\) | Singleton slope numerators | \(F'(0)\) |
|---:|---:|---:|---|---:|
| 1 | 0 | 22 | \((-3876,-952,-136)\) | \(127/360360\) |
| 1 | 1 | 23 | \((-3957,-1033,-163)\) | \(4129/12252240\) |
| 2 | 0 | 21 | \((-3910,-952,-136)\) | \(1/2860\) |
| 2 | 1 | 22 | \((-3964,-1033,-163)\) | \(229/680680\) |

Thus moving the seam changed the slopes by exactly \(\frac{-3}{1361360}(3,3,1)\) for \(m=1\) and \(\frac{-3}{1361360}(2,3,1)\) for \(m=2\). The change in the first base distinguishes the two cases without relying on cancellation among singletons.

For \((9,8,\ldots,1)/(8,1)\), **all 64 classes** vanished to order at least \(\lceil(|A|+1)/2\rceil\). Exactly 63 attained the bound; the exception was \(A=\{6\}\), of order two rather than one. The all-omitted class had coefficients in degrees zero through four equal to
\[
\left(0,\;0,\;0,\;0,\;-\frac{1}{36284982214440960}\right).
\]
Thus the cubic cancellation is exact, but does not extend to the quartic. The full polynomial had slope \(449/360360\) and positive coefficients through degree 36, including the quartic.

**Exact computation.** On each strict-partition interval \([\mu,\lambda]\), I used \(Z_{\alpha,\beta}=\mathbf1_{\alpha\subseteq\beta}\) and \(N=Z-I\). I counted weak \(b\)-step tails backward from \(\lambda\), marking base \(p+j-b-1\) when free row \(p\) first appeared at step \(j\), if that index lay in \([1,b]\). For each omitted set \(A\), I expanded \(\sum_h\binom{t-b}{h}(N^hW_A)_\mu\) exactly and checked that summing over \(A\) agreed coefficient by coefficient with the independent threshold-chain count \(\sum_h\binom{t}{h}(N^h)_{\mu,\lambda}\). The class identities look promising as a proof mechanism; these finite checks do not establish the conjecture.
