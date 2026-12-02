REPORT:

**The conjectured Schur positivity is false in exactly 12 variables.** Take
\[
\lambda=(22,20,18,16,14,12,10,8,6,4,2,0),\qquad
\mu=(13,11^{10},9),
\]
where \(11^{10}\) denotes ten parts equal to 11. Every adjacent gap of \(\lambda\) is exactly two, and \(s_\mu\) is nonzero in 12 variables. The exact certificate is
\[
[t^{52}s_\mu]P_\lambda(x_1,\ldots,x_{12};-t)=2080-2082=\boxed{-2}.
\]

**How to reproduce the counts.** Put \(\delta=(11,10,\ldots,0)\). Multiplying the stated symmetrization by the Vandermonde makes the Schur coefficient the coefficient of \(x^{\mu+\delta}\) in \(\operatorname{Alt}(x^\lambda\prod_{i<j}(x_i+t x_j))\), where \(\operatorname{Alt}\) is the signed permutation sum. Choosing \(t x_j\) in all 66 factors gives exponent vector \(a=(22,21,\ldots,11)\). To reach \(t^{52}\), switch exactly 14 factors from \(t x_j\) to \(x_i\).

The target vector is \(b=\mu+\delta=(24,21,20,19,18,17,16,15,14,13,12,9)\). Process positions \(i=1,\ldots,12\) in order. Assign an unused target entry \(b_j\) to position \(i\). If \(k\) previously switched edges end at \(i\), choose exactly \(b_j-a_i+k\) distinct later endpoints for switches starting at \(i\); discard impossible choices. Among assignments with exactly 14 switches, **2,080** have even target permutation and **2,082** have odd target permutation.

An independent extraction eliminating the last variable agreed with \(r+3-2\binom{r+1}{3}+\binom{r+1}{5}\) for every \(1\le r\le12\) tested. The selected coefficient was negative for \(r=3,\ldots,8\), with values \(-2,-12,-26,-40,-46,-31\), then positive again at \(r=9\) with value \(24\).
