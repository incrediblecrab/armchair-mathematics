REPORT:

**No counterexample. The exact case split gives \(s_{28}(C_4^6)=46\), without assuming the reported \(s_{24}(C_4^6)=42\).** At length 46 the minimum unrestricted indexed coefficient \([z^{18}X^{\sigma(S)}]\prod_i(1+zX^{g_i})\) is **1**, not 0. By complementation this coefficient is exactly \(N_{28}(S)\).

The proposed 18-pair packing works for **every set of at least 38 distinct parity sites**, regardless of lifts. At the 38-site boundary, removing three preliminary double switches left 3,913 normalized quotient tables satisfying the required cut condition; all 3,913 admitted the remaining switches while preserving an affine frame for the ordinary pairs. The packing is sufficient, not necessary: a parity hyperplane with only two indices outside it cannot supply the three disjoint crossings the packing requires.

For the full upper bound, let \(m\) be the maximal number of disjoint equal-parity pairs and \(B\) their divided sums. The \(46-2m\) leftover parities are distinct.

| \(m\) | How the search forces \(N_{28}>0\) |
|---|---|
| 0–4 | At least 38 distinct leftovers give the original packing. |
| 5–11 | Switching between two whole pairs supplements the parallel-pair switches. The quotient-table checks cover the thick cuts; for thin cuts, omitting at most two minority terms and adjusting the complementary length covers the remaining cases. |
| 12–17 | Restricted sumsets of distinct labels absorb a leftover block. In the tight full-rank 12-label case, all 89 normalized marked exceptions with a missing six-sum had a full five-sum layer. |
| 18–23 | With 18 distinct labels, the sole normalized obstruction to a zero 14-sum had a full 12-sum layer, absorbing a leftover parity-zero quartet. Any 19 distinct labels already contain a zero 14-sum. |

Repeated labels do not require the 42-term base. A disjoint zero four and zero eight suffice, as do two disjoint zero fours by the checked 30-term congruences. At \(m=12,13\), the repeated-label search checked 1,536 and 540 normalized marked tables respectively, leaving none unresolved; the smaller-rank exceptions were covered by the switching or dense-site cases.

**Exact coefficient check on nonpackable inputs.** Write \(b(x)\) for the five low binary digits of \(x\), least significant first, followed by a zero sixth coordinate. Take \(b(0),\ldots,b(29)\), replace \(b(0)\) by \(2e_6\), and add two copies each of \(b(0),\ldots,b(6)\). All 8,390,656 unordered two-term extensions of this 44-term core fail the packing cut. Of these, 4,435,594 were four-free; their smallest unrestricted coefficient was **288,029,806**, attained by appending \(b(31),e_6\). The core itself already had \(N_{28}=124,278,012\), so this family checks the coefficient computation rather than establishing the universal bound.

Sharpness is explicit: 27 zeros and three copies of each standard basis vector have length 45 and \(N_{28}=0\), since a zero sum can use no basis vector. Adding one zero gives exactly one indexed witness. This settles the tested parameter \((q,r,k)=(4,6,7)\), not the general conjecture.
