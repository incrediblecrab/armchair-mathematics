REPORT:
No counterexample among the six shapes. Adding the cell \((4,10)\) increases the slope for \(L=10\), leaves it unchanged for \(L=11\), and decreases it for \(L=12\), exactly as the residual recurrence predicts. All six slopes remain positive.

| \(L\) | \(S_0\) | \(S_1\) | \(S_1-S_0\) |
|---:|---:|---:|---:|
| 10 | \(7/10296\) | \(1193/1750320\) | \(1/583440\) |
| 11 | \(4127/12252240\) | \(4127/12252240\) | \(0\) |
| 12 | \(199/1113840\) | \(41507/232792560\) | \(-1/2771340\) |

For each shifted cell set \(P=\mathrm{SD}_{(L,9,8,6+g,5,2)}\setminus\mathrm{SD}_{(9,8,5)}\), I enumerated its row-and-column order ideals. Starting with \(A_0(I)=\mathbf1_{I=\varnothing}\), I computed \(A_j(I)=\sum_{J\subsetneq I}A_{j-1}(J)\) over ideals \(J\). Then \(C_j=A_j(P)\) counts strict chains, and choosing their \(j\) distinct filling values gives \(F(t)=\sum_j C_j\binom tj\). Exact expansion gave the slopes above and strictly positive coefficients in every degree \(1\) through \(|P|=L+8+g\).

Independently, the predicted integral evaluates to \(3(11-L)(L-3)!\,8!/(L+7)!\), matching all three differences. The zero at \(L=11\) is not equality of the polynomials: their values at \(t=2\) are \(466\) and \(492\). This supports the recurrence’s sign prediction at the seam, but does not prove the conjecture beyond these cases.
