REPORT:

**No counterexample among the 38 matroids tested.** For all 19 triples \(1\le a\le b\le c\) with \(6\le a+b+c\le9\), both the non-Pappus dual and its Pappus twin have exactly \(r-1\) **distinct, strictly negative** dual Chow zeros. This rules out the proposed parameter range, not larger expansions or other matroids.

I computed \(H^*\) by the top-column recurrence on dual flats, counting each extension from remaining class counts \(y\) to \(z\) with multiplicity \(\prod_i\binom{y_i}{z_i}\). I then extracted \(G\) from \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\). Every \(G\) was square-free. The exact Sturm variations and common sign certificates were:

| Dual rank \(r\) | Matroids | \(\deg G\) | \(V(-\infty),V(0),V(+\infty)\) | Points where every \(G\) alternates sign, starting positive |
|---:|---:|---:|:---:|:---|
| 9 | 6 | 4 | \(4,0,0\) | \(0,-13/4096,-1/16,-13/32,-\infty\) |
| 10 | 8 | 4 | \(4,0,0\) | \(0,-3/2048,-5/128,-7/32,-\infty\) |
| 11 | 10 | 5 | \(5,0,0\) | \(0,-3/4096,-3/128,-9/64,-5/8,-\infty\) |
| 12 | 14 | 5 | \(5,0,0\) | \(0,-3/8192,-7/512,-11/128,-11/32,-\infty\) |

Thus each consecutive pair of sign points brackets exactly one negative gamma root. Each such root gives two distinct negative reciprocal zeros of \(H^*\); in even rank the remaining zero is \(-1\).

Adding the Pappus line \(789\) **strictly decreased every gamma coefficient** in every twin pair, but did not move any root out of its certified interval. For example, at \((3,3,3)\) the ascending gamma vectors were
\[
\begin{aligned}
\text{non-Pappus}:&\quad(242,751947,65425580,859064761,2321432159,1029660794),\\
\text{Pappus}:&\quad(215,651018,56292539,737248089,1989081578,881137008).
\end{aligned}
\]
The dual hyperplane count fell from \(587\) to \(452\), a difference of \(135=5abc\); the independent primal-circuit count matched the computed dual hyperplane count in all 38 cases.
