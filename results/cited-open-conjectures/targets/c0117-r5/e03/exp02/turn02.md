REPORT:
**No counterexample on the lower-shoulder grid.** All 1,260 tested coefficients \(D=[x^d](P_{m-1}P_{n+1}-P_mP_n)\) were strictly positive. There was net outflow in 224 cases, but even the largest consumed less than 62.464% of the loss needed to reach \(D=0\).

I reconstructed the integer rows through size 129 from Gessel’s determinant and checked that each row summed to \(s!\). The width minimizing \(\lvert p_s(k)-1/2\rvert\) was 7 for \(64\le s\le81\), 8 for \(82\le s\le104\), and 9 for \(105\le s\le127\). For all seven offsets at every prescribed pair, the full integer convolution agreed with the independent transition count \(mD=(n+1-m)R+I_\#-O_\#\), where \(R=[x^d]P_mP_n\).

| Gap \(n-m\) | Positive \(D\) | Net outflows | \(\lfloor 10^{12}\max (O_\#-I_\#)/((n+1-m)R)\rfloor\) |
|---:|---:|---:|---:|
| 1 | 315/315 | 94 | 624635215304 |
| 5 | 315/315 | 85 | 582586218173 |
| 11 | 315/315 | 45 | 336333530250 |
| 19 | 315/315 | 0 | −203875597251 |

The largest loss share occurred at \((m,n,d)=(81,82,12)\); failure requires a share **greater than 1**. The smallest normalized margin occurred at \((104,105,14)\), with \(\lfloor10^{12}mD/((n+1)R)\rfloor=8{,}128{,}873{,}076\). There the proposed asymmetry was present: extending the long factor at width 9 raised its LIS with probability about \(0.45945\), while deleting from the short factor at width 8 lowered its LIS with probability about \(0.000002875\). Even there, the full coefficient stayed positive. The mechanism is insufficient on this grid; the result favors, but does not prove, Conjecture 1.3.
