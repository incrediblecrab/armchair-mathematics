REPORT: No counterexample. The 16,671 seed–top trials with \(q_U(x)=q_U(p)=0\) reduced to **15,062 distinct \((J,x,U)\)** across 7,084 tops. Exactly 1,464 pairs had positive defect somewhere in \([x,U]\), and every one had an eligible positive reflection neighbor.

| First filter settling the pair | Seed–top trials | Distinct \((J,x,U)\) |
|---|---:|---:|
| Eligible positive cover | 1,499 | 1,432 |
| Eligible positive longer jump, but no eligible positive cover | 36 | 32 |
| No positive defect anywhere in \([x,U]\) | 15,136 | 13,598 |
| Positive defect above \(x\), but no eligible positive neighbor | 0 | 0 |

Degrees counted **all** reflection edges in \(I_U\), including endpoints outside \(M_J\), by single-letter deletion from reduced words without discarding nonreduced deletion products. For pairs surviving both neighbor filters, I tested whether \(x\) belonged to the downward Bruhat closure of the positive coset maxima. This distinguishes positivity *above* \(x\) from positivity elsewhere: 13,496 of the 13,598 survivors had positive defect elsewhere in \(I_U\), but none had it above \(x\).

The first longer-jump-only cases occur at top length 15. For example, take \(m_{cd}=2\), all other off-diagonal exponents \(3\), \(J=\{c,d\}\), \(U=\texttt{abcabcabcadabcd}\), and \(x=\texttt{badac}\). Here \(|I_U|=908\) and \(d_U(x)=d_U(\texttt{badabc})=\ell(U)=15\), so the designated \(p=\texttt{badabc}\) has lost its defect. The complete eligible upward neighbor list is `abadac:15`, `bcadac:15`, `cbadac:15`, `bdabcd:15`, `acabadac:16`, `bcabacadac:15`. The sole positive witness is \(\texttt{acabadac}=(aca)x\), a jump of three.

The proposed counterexample mechanism is ruled out for these 22 seeds through top length 18. The evidence favors the assertion but does not prove it in general.
