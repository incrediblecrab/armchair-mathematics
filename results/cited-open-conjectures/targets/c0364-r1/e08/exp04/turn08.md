REPORT:

No counterexample occurs in the proposed family \(\delta=(s,2,3,t,3,2,s)\) for \(\eta=s\in\{1,2\}\) and any integer \(t\ge4\). Under the residual rank-eight filters, the smallest base coefficient is **15** for \(s=1\) and **97** for \(s=2\). Dropping the wall-cost filters does produce coefficients of three, but every one follows the binomial stretching law.

| Filters | Minimum at \(t=4\) | Minimum at \(t=5\) | Minimum at every \(t\ge6\) |
|---|---:|---:|---:|
| \(\eta=s=1\), Horn constraints only | 3 | 4 | 4 |
| Also require wall costs \(\le9\) per side and \(\le13\) total | 9 | 9 | 9 |
| Also require only Weyl minimizers | 15 | 15 | 15 |
| \(\eta=s=2\), with or without the wall-cost limits | 97 | 140 | 116 |

**Why the computation covers every \(t\).** At \(t=6+x\), the only growing state coordinate is the unused count of letter four after row four, \(6+x-u\), where \(u\le3\). I subtracted \(x\) from the fourth gap of both \(\lambda\) and \(\mu\). For every path, I checked that each normalized ballot or column bound has nonpositive slope in \(x\), and that a zero-slope bound attains each required maximum at \(x=0\). Thus the same 4,674 paths for \(s=1\), or 8,890 for \(s=2\), give the exact count on the entire ray. I screened the resulting gap cells against all 8,499 Horn inequalities. The tail minima are attained at \(t=6\); increasing both fourth gaps by \(x\) preserves the count without worsening any filter.

**The coefficient-three cases are genuine near misses.** All occur at \(s=1,t=4\) outside the wall-cost limits. In all 168 such clipped gap cells, exact tight-row dependencies and rational vertex enumeration gave an integral triangle with exactly three lattice points. Each triangle is therefore unimodular in its affine lattice, giving \(F(M)=\binom{M+2}{2}\) for every \(M\).

For example, take \(\lambda=(2,2,2,2,0,0,0,0)\), \(\mu=(3,3,2,2,1,1,0,0)\), and \(\nu=(4,4,3,3,2,2,1,1)\). Its three LR reading words share the first four rows `11|22|3|4`; their remaining rows are `31|42|5|6`, `31|52|4|6`, and `51|62|3|4`. This family is ruled out as a source of counterexamples, not the general conjecture.
