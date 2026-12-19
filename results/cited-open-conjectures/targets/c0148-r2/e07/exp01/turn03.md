REPORT:

No counterexample. Every Schur polynomial on both requested dominance intervals was nonzero, with strictly positive coefficients between its first and last nonzero degrees. All Schur targets outside those intervals vanish by dominance.

| Packed source \(\rho\) | \(h=-k\) | Source–target pairs | Positive entries, all degrees | Positive / zero / negative for \(h\le d\le\lfloor D/2\rfloor\) |
|---|---:|---:|---:|---:|
| \((5,5,4,2,2)\) | 2 | 135 | 9,521 | 4,825 / 1,790 / 0 |
| All 135 packed partitions of 18, including the preceding row | 2 | 9,203 | 813,191 | 408,504 / 101,131 / 0 |
| \((8,8,6,3,3)\) | 3 | 1,768 | 311,928 | 156,842 / 65,926 / 0 |

For \(W_\rho=q^{h\sum_i i\rho_i}J_\rho(X;q,q^{-h})/(q-1)^{|\rho|}\), the size-18 computation reproduced \([q^{50}s_{(3^6)}]W_{(5,5,4,2,2)}=53{,}217{,}115{,}940\). At size 28, exactly 84 of the 391 six-row targets survived. For example, \([s_{(5^4,4^2)}]W_{(8,8,6,3,3)}\) has support \([52,204]\) and coefficient \(27{,}010{,}300{,}188{,}829{,}242{,}657{,}054\) at degree 128.

The computation seeded the stable Macdonald recurrence with the cell product \(q^{A_\rho}\prod_c[h(\operatorname{leg}(c)+1)-\operatorname{arm}(c)]_q\) and checked every eigenvalue-gap division exactly. Balanced-radix reconstruction used \(B=2^{160}\) at size 18 and \(B=2^{256}\) at size 28. Each reconstructed polynomial recurrence had residual zero at \(B\), with every residual coefficient bounded in absolute value by less than \(B\); successive reduction modulo \(B\) therefore certifies the polynomial identities.

By the supplied packed-class reduction, this settles every partition of 18 at \(k=-2\) and the entire class of \((12,12,2,2)\) at \(k=-3\). The evidence favors Wilson’s conjecture but does not prove it in general.
