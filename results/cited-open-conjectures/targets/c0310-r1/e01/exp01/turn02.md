REPORT:

No counterexample exists for ranks \(2\) through \(5\) with total gap \(\sum I+\sum J-r(r-1)\le 20\). Every coefficient inspected was strictly positive. This rules out the gapped-minor hypothesis within the tested budget and supports, but does not prove, the unrestricted conjecture.

| Rank | Contiguous-row minors computed | Coefficients checked through degree \(\lfloor S/2\rfloor\) | Smallest coefficient | Ordered \((I,J)\) covered |
|---:|---:|---:|---:|---:|
| 2 | 121 | 1,012 | 1 | 3,146 |
| 3 | 358 | 3,972 | 4 | 12,679 |
| 4 | 717 | 10,403 | 144 | 27,528 |
| 5 | 1,125 | 21,099 | 82,944 | 42,849 |

I expanded \(c_n(t)=\prod_{h=1}^n(n+1-h+ht)\) and computed each determinant by cofactor expansion over \(\mathbb Z[t]\). For \(S=\sum I+\sum J\), homogeneity identifies \([t^k]\) with \([a^k b^{S-k}]\). Every determinant passed both the coefficient-reversal check and the independent constant-term check \(\prod_{j\in J}j!\prod_{p<q}(j_q-j_p)\). For example, \(I=(0,1)\), \(J=(0,2)\) gives \(c_0c_3-c_1c_2=4+19t+19t^2+4t^3\).

The Littlewood–Richardson expansion expresses each minor with gaps on both sides as a nonnegative integer combination of the tested minors at the same total gap. Thus the **2,321** directly computed determinants exclude a negative coefficient for all **86,202** ordered index pairs in scope.
