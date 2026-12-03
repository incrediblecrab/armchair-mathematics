REPORT:

**No counterexample through weight 20.** For each \(k=3,4,5\), the admissible-array counts for \(A=(k-2,1,0,0,1)\) and \(B=(k-3,3,0,0,0)\) both equal the coefficients of the conjectured product modulo \(q^{21}\). The common coefficients, in increasing weight \(N\), are:

| \(k\) | \(N=0,\ldots,6\) | \(N=7,\ldots,13\) | \(N=14,\ldots,20\) |
|---|---|---|---|
| 3 | 1, 1, 3, 5, 10, 15, 28 | 41, 69, 101, 159, 229, 348, 491 | 720, 1006, 1437, 1978, 2771, 3768, 5186 |
| 4 | 1, 1, 3, 5, 10, 16, 30 | 45, 77, 116, 186, 275, 425, 616 | 921, 1318, 1919, 2706, 3864, 5375, 7542 |
| 5 | 1, 1, 3, 5, 10, 16, 30 | 46, 79, 120, 194, 290, 452, 663 | 1000, 1448, 2130, 3038, 4382, 6169, 8747 |

The enumeration used the seven row-boundary values \((k_0,k_1,0,k_2,0,k_3,k_4)\) and rejected an array whenever the maximum path sum ending at any cell exceeded \(k\). Columns \(-1\) through \(26\) suffice: a path touching a nonzero entry at column \(i\le20\) takes only six steps. Independently expanding the product with modulus \(2k+8\) gave the table using the same unreduced theta exponents \(1,1,2,2,3,4,4,5,6,7,8,9\) for both profiles.

The counts distinguish levels \(3\) and \(4\) at weight \(5\), and levels \(4\) and \(5\) at weight \(7\), but never distinguish \(A\) from \(B\) at a fixed tested level. This profile pair gives no evidence against the explicit formula; the finite agreement does not prove it or Primc’s periodicity conjecture.
