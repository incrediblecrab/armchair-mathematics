REPORT:

**The six-packet hypothesis is ruled out.** Every proposed punctured-square lift contains a \(3m\)-element zero sum, for every odd \(m\ge3\), every choice of disjoint packet heights, and every puncture. This includes sheared squares. It does not settle the conjecture outside this family.

At \(n=9\), I counted zero-sum subsets directly among all \(\binom{17}{9}\) choices in each normalized case. The 1,728 adjacent-double cases had **207–387** zero-sum subsets each; the 1,728 opposite-double cases had **147–276**. Neither minimum was zero.

**Exact certificate for all \(m\).** Label the packets \(U,U,V,V,W,Z\), choosing \(U\) so both its packets are intact. In affine coordinates modulo 3, take \(U=(0,0)\), \(W=(0,1)\), and \((V,Z)=((1,0),(1,1))\) for adjacent doubles, reversed for opposite doubles. The finite search found these count profiles \((R,0,t_V,t_{V'},t_W,t_Z)\), displaying only the last four counts:

| \(R\) | Adjacent | Opposite |
|---|---|---|
| 3 | \((1,2,0,3)\) | \((1,2,0,3)\) |
| 5 | \((2,2,4,2)\) | \((2,3,1,4)\) |
| 7 | \((4,4,2,4)\) | \((3,4,2,5)\) |

For \(R=3\), interchange the last two counts if \(Z\) is punctured. Each profile has length \(3R\), label sum zero modulo 3, and both \(V\)-packets partial. The label-sum check survives any affine shear or translation because the length is divisible by 3.

Let \(\delta\) be the height difference between the two \(U\)-packets. It is a nonzero multiple of 3 modulo \(3m\), since the packets are disjoint. Write \(\gcd(\delta,3m)=3g\). Then \(L=m/g\) is odd and at least 3. Write \(L=R+6q\) using the table. Add \(6q\) to the first count and \(3q\) to each of the last four, then multiply all counts by \(g\). The resulting profile has length \(3m\), respects the puncture, and its height sum lies in \(3gC_{3m}\). Since \(\delta\) generates that subgroup, transferring some \(0\le s<L\) counts from the first \(U\)-packet to the second makes the height sum exactly zero.

The horizontal sum is already zero modulo 3. At least one \(V\)-packet is intact and partial; by Lemma 2.3 applied in \(C_m\), its fixed-size selections realize every horizontal correction in \(3C_{3m}\). Thus the profile yields distinct points with both sums zero modulo \(3m\), excluding a counterexample throughout the family.
