REPORT:

**No counterexample exists in this family.** For every integer \(h\ge8\), the row for \(M=(2h,3,1,4,2)\) and \(i=h-3\) has **eight distinct negative zeros**. This rules out the proposed collision on the entire ray, not just at the sampled multiplicities. It does not settle the conjecture for other families.

I computed the rows by maximal-label forest insertion, retaining exactly the terms with combined \(y,z\)-degree at most 16. Using the degree bound of 32, I reconstructed the five coefficients of the reduced quartic \(Q_h(s)\) from \(h=8,\ldots,40\) and checked them at \(h=41\). All five had degree 22 in \(u=h-8\). The exact sign certificate was:

| Polynomial in \(u\) | Degree | Sign at \(u=0\) | Descartes variations on \(u>0\) |
|---|---:|:---:|---:|
| Leading coefficient of \(Q_h\) | 22 | \(+\) | 0 |
| Constant coefficient of \(Q_h\) | 22 | \(+\) | 0 |
| Discriminant of \(Q_h\) | 132 | \(+\) | 0 |

At \(h=8\), the quartic’s descending coefficients were
\[
(11795372230742,\;-2496597352989260,\;42561199861313256,\;
-108057693031172816,\;23227409909736784).
\]
Its squarefree degree was 4 and its Sturm variations at \((-\infty,0,+\infty)\) were \((4,4,0)\), certifying four distinct positive zeros. None can collide, cross zero, or escape to infinity because the three polynomials in the table never vanish for \(u\ge0\). Each positive quartic zero \(s\) gives two distinct negative row zeros through \(t^2+(s+2)t+1=0\). An independent untruncated computation at \(h=9\) confirmed squarefree degree 8 and row Sturm variations \((8,0,0)\).
