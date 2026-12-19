REPORT:
**No counterexample occurs in the proposed scan.** For \(k=3\), \(\mu=(h,h,h)\), and every eight-part \(\lambda\vdash 3h\) with \(\lambda_1\le h\), the exact normalized Schur coefficients gave:

| \(h\) | Shapes tested | Zero polynomials | Positive \(q\)-terms | Negative \(q\)-terms |
|---:|---:|---:|---:|---:|
| 4 | 4 | 2 | 128 | 0 |
| 5 | 11 | 5 | 534 | 0 |
| 6 | 28 | 9 | 2,180 | 0 |

All 27 nonzero polynomials were strictly positive at every degree between their first and last nonzero terms. The sign test was applied **after** computing \(s_\lambda(Z)\) by dual Jacobi–Trudi, extracting the signed constant term, multiplying by the rectangular cell product, and dividing exactly by \(\operatorname{CT}(W)\) in \(\mathbb Z[q]\).

For the seed \(\lambda=(3,3,2,2,2,1,1,1)\), the full coefficient factors positively. Writing \([r]=1+q+\cdots+q^{r-1}\), it is
\[
[s_\lambda]\frac{J_{(5,5,5)}(x;q,q^3)}{(1-q)^{15}}
=q^9[2]^2[3]^2[4][5][6]^3[7][8][9][10]^2[11]^2.
\]
It has support exactly \(9\le d\le96\). The predicted zero at \(h=5,\lambda=(2^7,1)\) also held exactly. Thus the counterexample hypothesis is ruled out for the specified scan; the results support, but do not prove, the general conjecture.
