REPORT:
**No counterexample: every sequence in the proposed twisted-cycle family contains a zero-sum subsequence of length \(D+1\).**

For \(p=5,\ r=7\), we have \(D=29\). Extracting the degree-30 coefficient of the transfer-matrix trace and summing over the four marker choices gave these exact indexed counts at length 58:

| \(c\) | \(N_{30}(S)\) |
|---:|---:|
| 1 | 137,884,731,680 |
| 2 | 342,713,325,736 |
| 3 | 407,844,619,912 |
| 4 | 516,770,555,794 |

A direct witness rules out the whole family, not just these four cases. For any \(c\ne0\), let \(a\in\{1,\ldots,p-1\}\) represent \(c^{-1}\bmod p\). Start with the entire standard atom, including its marker. Remove one copy of \(e_{r-1}\) and \(p-2\) copies of \(e_1\); insert \(a\) copies of \(f_{r-1}\) and \(p-a\) copies of \(f_r\). The inserted sum equals the removed sum:
\[
a f_{r-1}+(p-a)f_r
=a(f_{r-1}-f_r)
=e_{r-1}-2e_1
=e_{r-1}+(p-2)e_1.
\]
Thus the sum stays zero while the length increases from \(D\) to \(D+1\). For \(r=mp+2\), this is exactly \(p\lceil D/p\rceil\). The twisted-cycle construction therefore cannot refute the conjecture; the computation does not decide the conjecture for other sequences.
