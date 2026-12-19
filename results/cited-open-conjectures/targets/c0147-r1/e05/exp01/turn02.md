REPORT:
No counterexample. Across all **5,467** tested \((\mu,\lambda,k,d)\) with \(2k\le d<3k\), the quadratic contribution \(E_{d-2k}\) was positive in **3,743** cases and zero in **1,724**. It was never negative, and it was always zero when \(A_d+B_{d-k}=0\). This rules out the proposed mechanism in the tested range; it does not prove Haglund’s conjecture.

| \(r\) | Dominated \(\lambda\) | Positive totals | Zeros: all summands zero | Zeros: cancellation |
|---:|---:|---:|---:|---:|
| 2 | 15 | 1,147 | 7 | 1 |
| 3 | 23 | 1,744 | 26 | 1 |
| 4 | 33 | 2,472 | 67 | 2 |

All four cancellation zeros came from \(A_d=-B_{d-k}\ne0\), with no quadratic contribution. For example, at \(\mu=(3^2,2^2,1^2)\), \(\lambda=(3,1^9)\), \(k=2\), \(d=5\), the exact coefficient is \(A_5+B_3+E_1=1-1+0=0\). The smallest **positive** totals involving cancellation were \(11,14,17\) for \(r=2,3,4\), respectively.

The computation used the Schur-basis Gram matrix from (2.1) modulo \((q^{36},t^3)\), followed by the full cell product (1.1) and division by \((1-q)^{|\mu|}\). In these shapes the top two cells of each column have arm zero, so the cell product reduces to \((1-t)^3(1-t^2)^3\equiv1-3t\pmod{t^3}\). Specializing \(t=q^2\) **before** Gram–Schmidt reproduced every coefficient through degree 5 for every dominated \(\lambda\). The previous nonhook off-diagonal control also matched exactly: 4,358 positives and 185 all-summand zeros, with a negative linear contribution in 3,169 cases.
