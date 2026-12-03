REPORT:

**No counterexample: the maximum splice gain was exactly zero in all 120 overlap cases.** For every tested pair \(P,Q\), the largest valid subfamily of \(P\cup Q\) had exactly \(M=|P|\) members.

| \((n,p,q)\) | Best product size \(M\) | \(P\) split \(a\) | \(Q\) splits \(b\) | Overlap cases |
|---|---:|---:|---|---:|
| \((30,2,2)\) | 170,532,508 | 14 | 12, 14, 16 | 43 |
| \((32,3,3)\) | 410,157,474 | 15 | 13, 15, 17 | 46 |
| \((37,2,5)\) | 11,451,347,744 | 10 | 8, 10, 12 | 31 |

Every feasible overlap was tested. In the two symmetric cases, complementation covers the other maximizing split, \(a=16\) and \(a=17\), respectively.

The exact integer flow saturated \(Q\setminus P\) in every case. For example, at \((37,2,5)\) with \(a=10\), \(b=12\), and overlap \(5\), both the supply and the verified flow were **8,405,073,220**. Saturation gives \(W(R)\le W(N(R))\) for every collection \(R\) of added profiles: the sets that must be removed weigh at least as much as the additions. By symmetry within each cell, the bound also applies to exchanges of individual sets.

This rules out the proposed two-product splice for these splits and parameters. It is consistent with the conjecture, but does not bound families outside the tested unions.
