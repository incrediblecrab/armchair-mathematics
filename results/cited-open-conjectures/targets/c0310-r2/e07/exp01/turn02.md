REPORT:

No counterexample. For \(I=(0,1,4,10)\), all **288,398 shoulder coefficients** were strictly positive across the 3,129 prescribed column sets. This rules out the negative-shoulder hypothesis for the entire scan, not just the 24 lowest \(E/O\) ratios at each degree.

| Degree \(D\) | Minors tested | Positive coefficients, including endpoints and midpoint | \(J\) minimizing \(E/O\) | \(\lfloor O/(E-O)\rfloor\) at minimum |
|---:|---:|---:|---|---:|
| 84 | 1,538 | 130,730 | \((15,17,18,19)\) | 38,284 |
| 104 | 1,591 | 167,055 | \((20,22,23,24)\) | 138,001 |

The exact fourth-order derivative screen gave \(E>O\) for every minor. That alone would not exclude a negative coefficient. I therefore expanded every determinant from \(C_n(t)=\prod_{h=1}^n(h+(n+1-h)t)\) using signed integer arithmetic and checked that \(\sum_k w(k)c_k=E-O\) in each case.

Despite stronger cancellation at degree 104, **every** coefficient list increased strictly to the midpoint and then reflected. By homogeneity, these are the ordinary coefficients \([a^{D-k}b^k]\) of the original minors. The evidence favors the conjecture but does not prove it beyond this family.
