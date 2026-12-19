REPORT:
**No counterexample in the specified search.** All 73 eligible pairs of non-reversal words with identical interval statistics gave different stable principal specializations. In every case, an exact coloring count at weight at most 22 separated the trees.

| Spine length | Nontrivial interval-statistic groups | Eligible pairs with leaf counts \(1\le a<b\le4\) and order \(20\)–\(50\) | First differing degrees |
|---:|---:|---:|---|
| 8 | 1 | 6 | 9, 12, 14 |
| 11 | 4 | 23 | 13, 14, 17, 20 |
| 14 | 12 | 44 | 15–19, 21, 22 |

For the seed `01001101` versus `01101001` with \((a,b)=(1,2)\), both series vanish through degree 8, and **\([q^9]\) is 2 versus 0**. The longest agreement was through degree 21: for `01001001101101` versus `01101101001001` with \((a,b)=(2,3)\), both trees have 49 vertices, and **\([q^{22}]\) is 1832 versus 1816**.

I counted colorings through weight 32 by conditioning on each successive spine color \(c\). A center with \(h\) leaves contributes \(q^c(\sum_{0\le j\le32,\ j\ne c}q^j)^h\), multiplied by the count for the preceding spine ending in a color other than \(c\). Truncation is exact through degree 32 because no coloring of that weight or less can use a larger color. Independently, evaluating the stable rational functions at \(q=2\bmod 1{,}000{,}000{,}007\) separated all same-order trees among the 146 retained, so no pair required a common-numerator test.

Matching interval statistics therefore produced no collision in this family and parameter range. Conjecture 2.11 remains unresolved by this test.
