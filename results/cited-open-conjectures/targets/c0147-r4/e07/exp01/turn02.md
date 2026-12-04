REPORT:

**The size-10 hypothesis is verified for every positive integer \(k\).** All 818 dominance-allowed pairs \((\mu,\lambda)\) among the 42 partitions of 10 have normalized Schur coefficients in \(\mathbb Z_{\ge0}[q]\). All other pairs vanish by triangularity. There is no size-10 counterexample; the conjecture at arbitrary size remains open on this evidence.

For each pair, the computation recovered \(B(q,t)=[s_\lambda]J_\mu=\sum b_{ab}q^at^b\) from the Gram matrix (2.1) and cell product (1.1). Since \(\deg_q B\le45\), substituting \(t=q^{46}\) kept every pair of exponents distinct. Two-prime interpolation recovered the signed integers exactly: the modulus product exceeded twice the coefficient bound \(2^{10}(10!)^2\).

With \(R=1+\sum_{c\in\mu}\operatorname{arm}(c)\), the exact sign counts were:

| Entries tested | Positive | Zero | Negative |
|---|---:|---:|---:|
| Quotient coefficients, \(1\le k<R\) | 2,438,582 | 231,040 | 0 |
| Newton coefficients, \(k\ge R,\ r<R\) | 2,224,933 | 301,747 | 0 |
| Mixed Newton coefficients, \(k\ge R,\ r\ge R\) | 717,777 | 119,928 | 0 |

**Why the last two rows cover infinitely many \(k\):** Write \(d=hk+r\), \(0\le r<k\). The coefficient of \(q^d\) in the quotient is
\[
\sum_{a+kb\le d} b_{ab}\binom{d-a-kb+9}{9}.
\]
For fixed \(h,r\) with \(r<R\), the contributing terms do not change with \(k\ge R\), so this is a polynomial of degree at most nine in \(k-R\). For \(r\ge R\), the cutoff is exactly \(b\le h\), giving a polynomial of total degree at most nine in \(r-R\) and \(k-r-1\). These variables are nonnegative integers, so the nonnegative Newton coefficients certify every value, not just the samples. Exact division at ten distinct \(k\) per shape also certifies polynomiality for all \(k\): for \(j<10\), the \(j\)-th derivative of \(B(q,q^k)\) at \(q=1\) has degree at most \(j\) in \(k\) and vanishes at all ten samples.

One reproducible value is \(\mu=(4,3,2,1)\), \(\lambda=(3,3,2,2)\), \(k=11\): the coefficient of \(q^{35}s_\lambda\) in \(J_\mu(x;q,q^{11})/(1-q)^{10}\) is **793,965,307**.
