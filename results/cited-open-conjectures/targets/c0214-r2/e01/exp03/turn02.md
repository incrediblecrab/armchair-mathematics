REPORT:

**No counterexample exists in the tested range.** Every coefficient is nonnegative for every skew shifted shape with \(\lambda_1\le 9\), and for all 22,526 nonempty shapes with \(\lambda_1\le 13\) and one of the three specified inner boundaries.

For \(\lambda_1\le 9\), the exact linear coefficients on all 91,866 proper intervals were **62,230 positive, 29,636 zero, and none negative**. To obtain these signs, I counted strict inclusion chains \(C_k=((Z-I)^k)_{\mu,\lambda}\). The threshold ideals of a filling give
\[
|\mathrm{ShPP}_{\lambda/\mu}(t-1)|=\sum_k C_k\binom tk,
\qquad
[t]|\mathrm{ShPP}_{\lambda/\mu}(t-1)|
=\sum_{k\ge1}(-1)^{k-1}C_k/k.
\]
Thus \(L=\log Z\) is entrywise nonnegative throughout this range. Since \([t^j]Z^t=L^j/j!\), this certifies **all degrees**, not just the linear term.

For \(\lambda_1\le 13\), I expanded the same chain counts exactly in every degree:

| Inner boundary \(\mu\) | Nonempty shapes | Priority shapes | Smallest positive linear coefficient |
|---|---:|---:|---:|
| \((5,3,1)\) | 8,085 | 2,132 | \(41717/686439600\) |
| \((7,5,3,1)\) | 7,721 | 1,320 | \(6679/108385200\) |
| \((9,7,5,3,1)\) | 6,720 | 603 | \(133691/2059318800\) |

All three minima were attained at \(\lambda=(13,12,\ldots,1)\). Across the 4,055 priority shapes, **all 170,898 coefficients in degrees \(1\) through \(|\lambda|-|\mu|\) were strictly positive**. More generally, if a tested shape had \(c\) edge-connected components and \(m\) cells, its coefficients were zero below degree \(c\) and positive from degree \(c\) through \(m\).

This rules out the proposed bounded family as a source of counterexamples and supports, but does not prove, the unrestricted conjecture.
