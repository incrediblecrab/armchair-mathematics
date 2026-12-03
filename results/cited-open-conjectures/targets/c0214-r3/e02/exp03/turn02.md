REPORT:

**None of the 12 proposed rank cuts is a counterexample.** All 842 positive-degree coefficients of \(F(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\) were strictly positive; the only zeros were the 12 constant terms.

The exact linear coefficients were:

| \(b\) | \(u=\lfloor b/2\rfloor+1\) | \(u=\lfloor b/2\rfloor+2\) | \(u=\lfloor b/2\rfloor+3\) |
|---:|---:|---:|---:|
| 12 | \(170977/1338557220\) | \(86263/669278610\) | \(119813/892371480\) |
| 13 | \(409/6709560\) | \(9109/148728580\) | \(23963/382444920\) |
| 14 | \(4363/148728580\) | \(401/13498056\) | \(60397/2007835830\) |
| 15 | \(29905/2117354148\) | \(16562627/1164544781400\) | \(231632/16174233075\) |

I counted \(F(k)\) by chains of threshold ideals, interpolated \(H\) over the rationals, and expanded \(F\) to check every coefficient. Each polynomial matched an additional filling count not used in interpolation. The smallest linear coefficient occurred at \((b,u,v)=(15,8,24)\), with \(d=96\), \(h=17\), \(F(2)=32284\), and \(F(3)=286863401\).

For each fixed \(b\), cutting one more rank from each end **increased** the linear coefficient. At each fixed offset \(u-\lfloor b/2\rfloor\), increasing \(b\) decreased it, but it stayed positive. The proposed parameter range is ruled out; it supports the conjecture without proving it in general.
