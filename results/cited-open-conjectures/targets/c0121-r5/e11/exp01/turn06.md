REPORT:

**Conjecture 1.1(2) is false for log-concavity in type \(A_9\).** In the 12-gon, take \(M=p_{05}^{14}p_{14}p_{57}^{2}p_{79}\) and use the ordered initial seed
\[
T=(p_{02},p_{26},p_{35},p_{36},p_{68},p_{69},p_{6,10},p_{6,11},p_{06}).
\]
At exponent vector \((7,-8,6,q,-1,0,-1,-1,6)\), the complete \(p_{36}\)-slice is
\[
(a_{-8},a_{-7},a_{-6})=(102960,25740,6864),\qquad a_q=0\text{ otherwise}.
\]
Thus \(a_{-7}^2-a_{-8}a_{-6}=\mathbf{-44\,169\,840}\). In contrast, the four factors of \(M\) are noncrossing: adjoining \(p_{04},p_{07},p_{09},p_{0,10},p_{13}\) gives a seed in which \(M\) is a single monomial and hence log-concave.

**Exact coefficient certificate.** Write \(s=p_{06}\). Ptolemy gives \(s p_{57}=p_{05}+p_{07}\). At \(s=1\), let \(A_k(q)\) be the coefficient at \((7,-8,6,q)\) in \(p_{05}^{14+k}p_{14}\), and \(B_k\) the coefficient at \((-1,0,-1,-1)\) in \(p_{07}^{2-k}p_{79}\), using the left and right coordinates of \(T\), respectively. Exact Ptolemy expansion gives:

| \(k\) | \(A_k(-8)\) | \(A_k(-7)\) | \(A_k(-6)\) | \(B_k\) |
|---:|---:|---:|---:|---:|
| 0 | 0 | 6435 | 3432 | 2 |
| 1 | 51480 | 6435 | 0 | 1 |
| 2 | 0 | 0 | 0 | 0 |

Summing \(\binom{2}{k}A_k(q)B_k\) gives the displayed row. The grading \(\deg p_{ij}=(-1)^i+(-1)^j\) forces the separator exponent to be \(6\) throughout. Independent expansion with all nine variables retained gave the same three entries.

The proposed mechanism works: opposite flanks come entirely from different resolutions, and \(a_{-8}a_{-6}/a_{-7}^2=16/15>1\). **This does not refute unimodality:** the witness row is decreasing, and all 151,498 nonempty coordinate slices of this expansion were unimodal.
