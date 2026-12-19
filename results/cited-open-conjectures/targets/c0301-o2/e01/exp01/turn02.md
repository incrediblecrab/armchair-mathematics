REPORT:
**No counterexample through weight 24.** For \(A=(k-2,2,0,0,0)\) and \(B=(k-1,0,0,1,0)\), both admissible-array counts equal the displayed product coefficient at every degree \(0\le d\le24\) for all four tested levels.

| \(k\) | \([q^{24}]\,F_A\) | \([q^{24}]\,F_B\) | \([q^{24}]\) product |
|---:|---:|---:|---:|
| 2 | 5,484 | 5,484 | 5,484 |
| 3 | 13,201 | 13,201 | 13,201 |
| 4 | 18,942 | 18,942 | 18,942 |
| 5 | 22,094 | 22,094 | 22,094 |

The enumeration included the fixed boundary labels in path loads but not in partition weight. It added parts in nondecreasing cell order, counting each frequency array once and rejecting an addition whenever it would raise a path load above \(k\). Checking paths starting at even indices \(0,\ldots,30\) is exhaustive: a seven-row path has only six steps, so a path starting above 30 cannot reach a part of size at most 24 or a boundary label. The product was expanded independently using all twelve theta exponents with multiplicity.

The counts distinguish successive levels starting at degrees \(4,6,8\), respectively, but never distinguish \(A\) from \(B\) at the same level in the tested range. The proposed collision therefore gives no evidence against Conjecture 4.2; the finite agreement does not prove an all-degree triality symmetry or Primc’s periodicity claim.
