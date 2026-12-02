REPORT:

**No nonexempt counterexample exists at \(n=39\).** The exact search found 14,096,303,342 nonconstant minimum ranks, matching Burnside’s count. Of their 14,096,303,341 consecutive pairs, exactly 316 failed the displayed one-bit test: one after each exempt source, and none elsewhere.

| Predecessor’s least period | Failed steps | Highest differing rank bit (LSB = 1) | Displayed distance | Minimum distance over rotations |
|---:|---:|---:|---:|---:|
| 13 | 315 | 28 | 3 | 3 |
| 3 | 1 | 38 | 13 | 13 |

**UNSAT certificate for arbitrary \(b\).** At every occupied rank-trie split, let \(C\) start the right child, \(u\) be the largest minimum rank on the left, and \(v\) the smallest on the right. Whenever \(u\) was nonexempt, the checker verified \(C-1-u=v-C\). Thus \(u\oplus v=2^k-1\) for the split bit \(k\), so \(g(v)\) is a one-bit flip of \(g(u)\). This blocks every right-child endpoint \(b\ge v\); every earlier nonexempt left source already has a blocking flip within the left child by induction. Across all 39 split positions, this ruled out **all 99,352,882,837,177,990,233** ordered minimum-rank pairs \(a<b\) with nonexempt \(a\). Turn 5 contains the replayable checker; its output SHA-256 is `302e1349b0b282cd0bb369459b19d7f2176db24d686edbe93159e67f894e17c7`.

An independent closed-walk count reconstructed all 316 exceptional successors and certified their open gaps empty. The smallest is \((0^{12}1)^3\to(0^{11}11)^3\), at ranks \(134{,}201{,}345\to134{,}234{,}114\). Left rotation by 13 lowers the rank of **every one of the 32,768 interior words**. The minimum rotational distance is 3, but the predecessor is a cube with root weight one, so it is exempt.

The proposed search is exhausted at length 39. The result supports the conjecture for every internal step at this length; it does not settle other lengths.
