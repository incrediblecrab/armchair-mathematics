REPORT: None of the six \(G_2(q)\) actions is a counterexample. The smallest derangement proportion is \(448/1053\), for the degree-\(351\) action of \(G_2(3)\). It exceeds \(89/325\) by exactly \(307/2025\).

| \(q\) | Degree, \(\mathrm{SL}_3(q):2\) stabilizer | Exact \(\delta\) | Degree, \(\mathrm{SU}_3(q):2\) stabilizer | Exact \(\delta\) |
|---:|---:|---:|---:|---:|
| 3 | 378 | \(2447/4536\) | 351 | \(448/1053\) |
| 5 | 7,875 | \(61793/118125\) | 7,750 | \(72151/155000\) |
| 7 | 58,996 | \(1698093/3303776\) | 58,653 | \(592913/1231713\) |

**Exact certificate.** Each entry `f:N` below means that exactly \(N\) elements of the line stabilizer \(H\) fix \(f\) lines of the prescribed type, summing class sizes for representatives with the same \(f\). Weighting each fixed-line incidence by \(1/f\) counts every nonderangement exactly once. By transitivity, this gives \(\delta=1-\bigl(\sum_f N_f/f\bigr)/\sum_f N_f\).

```text
q  type  f:N
3  SL    1:1728  2:4914  3:1872  6:1638  9:624  18:351  54:104  378:1
3  SU    1:4752  3:6300  9:672  15:315  27:56  351:1
5  SL    1:213000  3:364250  5:74400  15:72850  25:14880  75:3875  375:744  7875:1
5  SU    1:260000  2:141750  4:210000  5:75600  10:49350  25:15120  70:3675  250:504  7750:1
7  SL    1:3929408  4:5591586  7:804384  28:798798  49:114912  196:19551  1372:2736  58996:1
7  SU    1:4321800  3:2359840  5:3097290  7:809088  21:602602  49:115584  189:18963  1029:2064  58653:1
```

To reproduce the fixed-line counts, use the negative octonion norm \(Q\). In split coordinates, \(Q(r,u,v)=r^2+u^Tv\); \(A\in\mathrm{SL}_3(q)\) acts by \((r,Au,A^{-T}v)\), and the outer involution acts by \((-r,-v,-u)\). Count vectors with \(Q=1\). In unitary coordinates, take a nonsquare \(d\), write \(z\in\mathbb F_{q^2}^3\), and use \(Q(r,z)=dr^2-\bar z^Tz\). Here \(A\in\mathrm{SU}_3(q)\) acts by \((r,Az)\), and the outer involution by \((-r,\bar z)\). Count vectors with \(Q=d\). For each \(H\)-class representative, count in **both** the \(+1\) and \(-1\) eigenspaces and divide the combined count by two: each qualifying line contains exactly two vectors of the target norm. At \(q=3\), direct enumeration of the projective lines independently reproduced both histograms.

Across the three tested values of \(q\), the split proportions decrease toward \(1/2\) and the unitary proportions increase toward it. These six actions are ruled out; the computation does not settle the universal bound.
