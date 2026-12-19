REPORT:

**Every ordered pair \(\mu,\lambda\vdash 10\) passes for every integer \(k\ge1\).** Of the 1,764 pairs, 946 vanish by dominance. All 818 remaining pairs have nonzero Schur numerators and were certified. Size ten therefore cannot supply a counterexample; this does not settle Haglund’s conjecture in other sizes.

I reconstructed \(B(q,t)=[s_\lambda]J_\mu(x;q,t)\) by Schur-basis Gram–Schmidt using (2.1), followed by the cell product (1.1). Interpolation used a nonsingular \(46\times56\) grid modulo each of \(180000017\) and \(190000003\). Their product, \(34200003770000051\), exceeds twice the coefficient bound \(2^{10}(10!)^2\), so signed CRT reconstruction is unique. The largest recovered coefficient in absolute value was \(13{,}698\).

| Exact test | Positive | Zero | Negative |
|---|---:|---:|---:|
| Quotient coefficients for \(1\le k\le A\) | 2,438,582 | 231,040 | 0 |
| Newton coefficients in 252,668 band windows | 2,224,933 | 301,747 | 0 |
| Mixed Newton coefficients in 15,231 gap windows | 717,777 | 119,928 | 0 |

**Why this covers unbounded \(k\):** Write \(B=\sum b_{ai}q^at^i\), with \(A=\sum_c\operatorname{arm}(c)\). For \(k>A\), write \(d=jk+r\), \(0\le r<k\). The actual quotient coefficient is
\[
\sum_{a+ki\le d} b_{ai}\binom{d-a-ki+9}{9}.
\]
For fixed \(j,r\) with \(r\le A\), the contributing terms are fixed, giving a polynomial of degree at most nine in \(k-A-1\). For \(r>A\), exactly the terms with \(i\le j\) contribute, giving a polynomial of total degree at most nine in \(k-r-1\) and \(r-A-1\). These coordinates are nonnegative integers. The tested forward differences are the coefficients in the corresponding binomial bases, so their nonnegativity certifies every point in each window. No window was left uncertified.

Two exact checkpoints, both for \(\lambda=(3,2,2,1,1,1)\), are \([q^{57}s_\lambda]J_{(4,3,2,1)}(x;q,q^{12})/(1-q)^{10}=73{,}327{,}419{,}231\) and \([q^{71}s_\lambda]J_{(5,3,1,1)}(x;q,q^{13})/(1-q)^{10}=518{,}539{,}334{,}501\).
