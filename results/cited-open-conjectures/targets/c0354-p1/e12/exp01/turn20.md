REPORT:
**No counterexample found.** At \((n,p,q)=(25,4,4)\), any family beating the best product must omit at least **433,403** of its **1,260,872** sets and add at least **433,404** sets outside it. This exclusion allows arbitrarily many simultaneous replacements and charges each shared deletion only once.

| \((n,p,q)\) | Product radius \(r\) | Best product count \(B\) | Minimum deletions required for a strict win |
|---|---:|---:|---:|
| \((25,4,4)\) | 4 | 1,260,872 | 433,403 |
| \((35,8,10)\) | 3 | 20,398,000 | 11,341,573 |
| \((26,4,5)\) | 3 | 1,740,288 | 562,794 |

**Priority certificate.** Take \(P=\{F:|F\cap[12]|\ge8,\ |F\cap\{14,\ldots,25\}|\le4\}\). Its rank-\(\le12\) and rank-\(\ge13\) parts each contain 630,436 sets. Under a total deletion budget of 433,402, reverse-complement symmetry lets the low-rank loss be at most 216,701. Turn 19 split that loss into three exhaustive intervals: \([0,176858]\), \([176859,196740]\), and \([196741,216701]\). The corresponding integer flows saturated the entire eligible outside weight: **957,155**, **917,530**, and **929,674**, respectively. Thus every eligible outside selection costs at least its weight in conflicting product types. The larger budget of 490,141 was **not** certified.

Shared savings did appear before checking compatibility. Allowing outsiders from both neighboring products at radii 3 and 5 gave a relaxed gain of **103,608** at the priority case. After enforcing outside conflicts, the exact gain within the union of the three products was **zero**, even for partial orbits. Turn 6 contains the portable certificate: 143 conflicting pairs, 60 walks of length five, and 17 of length seven.

**Unrestricted slack-17 results.** Two near-tied cases were resolved exactly: \(2^{53}w(53,16,20)=625,879,956\) and \(2^{62}w(62,20,25)=2,268,127,872\), both product counts. One boundary detail matters for replaying Turn 10: a diameter bound of 16 alone does not restrict a punctured 16-cube. In the affected fixed-parity rows, however, distance 16 forces both original defect sums \(a+b\) to be zero. A projected antipodal pair must therefore have both projections of rank 8. Counting antipodal pairs gives the bound actually used, \(2^{15}+\binom{16}{8}/2=L(16,8)\).

Across \(2\le p\le q\), the layer and seed sieves left **at most 1,569 parameter pairs**, all with \(q\le83\), where a slack-17 violation could remain. The evidence favors the product: the shared-deletion mechanism is real in the relaxation, but no positive gain survived an exact compatibility check. Larger unrestricted trades at \((25,4,4)\), and the conjecture in general, remain unresolved.
