REPORT:

**No counterexample occurs among the 84 double dilations or their 24 single-index controls.** All 2,954 positive-degree coefficients of the double dilations and all 588 of the controls were strictly positive; every constant term was zero. This excludes the tested family in every degree, not just the linear term.

The pair \((p,q)=(3,4)\) uniquely minimized \(L=[t]\Omega(t)\) at each dilation size:

| \(s\) | Cells \(m\) | Chain length \(h\) | Minimum \(L\) | Control \(L\), \(p=3\) | Control \(L\), \(q=4\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 29 | 9 | \(617/1021020\) | \(79/60060\) | \(239/180180\) |
| 3 | 46 | 13 | \(1109/8314020\) | \(739/1225224\) | \(4/6545\) |
| 4 | 67 | 17 | \(3231/106234700\) | \(4691/16628040\) | \(433/1511640\) |

The overall minimum occurs at \((14,12,11,10,9,8,6,5,4,3,1)/(11,5)\), with \(\Omega(1)=1\), \(\Omega(2)=11046\), and \(\Omega(3)=29146548\). For each shape, I counted \(\Omega(j)\) by ideal multichains, interpolated \(\Omega(t)/\binom{t+h-1}{h}\) exactly from \(j=1,\ldots,m-h+1\), and expanded back into ordinary powers. Each reconstructed polynomial matched the held-out count at \(j=m-h+2\).

For all 28 pairs, \(L\) decreased strictly from \(s=2\) to \(3\) to \(4\). Every double dilation also had smaller \(L\) than both controls, whether the mixed cell \((p,q)\) belonged to the seed (13 pairs) or not (15 pairs). The decrease is real, but it does not establish a sign crossing. The results support the conjecture on these shapes without settling it in general.
