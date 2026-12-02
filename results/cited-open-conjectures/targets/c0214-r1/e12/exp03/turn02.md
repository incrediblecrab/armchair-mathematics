REPORT:
All 21 shapes had a strictly positive linear coefficient \(L=[t]\lvert\mathrm{ShPP}_{\lambda/\mu}(t-1)\rvert\). At each fixed \(N\), both \(L\) and the normalized sum \(\rho=L/\sum_i|L_i|\) **increased** at every step from \(r=-2\) to \(r=4\), including all three endpoint losses. The threshold mechanism did not produce a counterexample; this test does not settle the conjecture.

The five signed endpoint contributions, in row order, have the following compact exact form for all seven tested \(r\):
\[
(L_1,L_2,L_3,L_4,L_5)
=\frac1D\left(0,\ A,\ -B(4-r),\ C\binom{3-r}{2},\ -E\binom{3-r}{3}\right),
\]
where a binomial is zero when its upper index is below its lower index.

| \(N\) | \(A\) | \(B\) | \(C\) | \(E\) | \(D\) |
|---:|---:|---:|---:|---:|---:|
| 24 | 465428353255124326 | 595602 | 45675 | 1827 | 395406984649773333615840 |
| 32 | 777628996262829478130 | 62382 | 3663 | 111 | 2238626690006489582315115600 |
| 40 | 1625701140345170250548113382 | 6115890 | 290895 | 7095 | 12468631907599650544781463710666400 |

Row 2 dominated throughout. Even at the strongest cancellation, \((N,r)=(24,-2)\), the exact ratio was \(\rho=232714176625994597/232714176629586479\), less than \(1.6\times10^{-11}\) below one. At \(r=4\), row 2 supplied the entire linear coefficient for all three \(N\). The smallest unnormalized \(L\) occurred at \((40,-2)\) and was \(812850570172585125257128021/6234315953799825272390731855333200\).

I extracted each contribution by exact interpolation of the bordered Pfaffian. For every shape, the summed counts gave \(\Omega(1)=1\), matched an independent strict-partition interval count at \(t=2\), and matched direct column-by-column filling counts at \(t=3\). Forward differences of the summed counts reproduced every reported \(L\).
