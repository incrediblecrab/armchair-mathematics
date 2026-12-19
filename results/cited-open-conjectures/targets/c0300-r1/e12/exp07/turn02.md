REPORT:
**No counterexample: all 512 parameter choices satisfy \(\chi_f(G)\le 8/3\).** For each of the 16 sheet choices modulo global exchange and all 32 length choices, eight equally likely independent sets were verified to contain every vertex exactly three times, including the path interiors. No sheet symmetry was imposed on the law. For 15 sheet choices, one branch-vertex law covered all 32 length choices; for the remaining choice, two laws sufficed.

For the specified seed \((0,1,0,1,0)\), lengths \((2,3,2,3,2)\), the five endpoint intersection probabilities were exactly \((1,0,1,0,1)/8\). Here is a certificate on the **full expansion**. Each hexadecimal byte is a vertex mask: choose one of eight bit positions uniformly and take the vertices having that bit set. Within each sheet, vertices are ordered \(0,\ldots,15\); path interiors are listed from patch to cap in spoke order.

```text
sheet 0:    07 38 c4 23 a8 51 a8 51 86 70 0b c2 86 29 86 31
sheet 1:    e0 16 89 46 1c c2 0d d0 29 86 70 38 38 07 38 07
interiors:  (1c) (38 c2) (86) (38 86) (c4)
```

Every mask has three set bits, and adjacent masks have bitwise AND zero. The seed has \(n=39\) and exact \(\alpha=17\). Across the family, the smallest value of \(8\alpha-3n\) was \(14\), attained in six parameter choices with \(n=38,\alpha=16\).

The asymmetric-subdivision hypothesis is ruled out for this family. The certificates establish the fractional upper bound here, not equality or the general conjecture.
