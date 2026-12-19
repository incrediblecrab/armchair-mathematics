REPORT:

Every overlap-filter survivor at \(p=41\) and \(p=43\) had a binary rank certificate. **No counterexample exists at either modulus:** for every \(B\subseteq\mathbb Z/p\mathbb Z\), the exact maximum is \(2^{p-|B|}\). This supports the conjecture but does not settle it for general \(n\).

| \(p\) | Affine/complement classes | \(H\le 2/3\) | \(H>2/3\), rank-certified | Translate ranks checked per side |
|---:|---:|---:|---:|---:|
| 41 | 670,460,217 | 670,438,437 | 21,780 | 892,980 |
| 43 | 2,435,292,431 | 2,435,264,859 | 27,572 | 1,185,596 |

The census enumerated smaller sides of size \(k\le7\) directly. For \(k\ge8\), the sharper overlap bounds force every survivor to have a shift adding at most four points. Scaling that shift to \(1\) gives a mask with at most four cyclic runs. Size seven produced the most survivors at both primes; **4,100** of those classes at 41 and **6,049** at 43 had no shift adding at most four points, so direct enumeration mattered.

For every survivor, independent binary elimination verified rank \(k\) on **every** translate of \(B\), and rank \(p-k\) on every translate of its complement using the dual code. Distinct strings in a row-space coset therefore differ somewhere on each translate, so their intersection cannot contain one. A valid family takes at most one string per coset, and the star attains that bound. No masks remained for signature search.

**Rebuildable example.** At \(p=43\), take \(B=\{4,5,\ldots,19,31\}\). Its exact overlap sum is \(H=16397/16384\), above the filter threshold. Label the 17 positions of \(B\), in increasing order, by \(2^0,\ldots,2^{16}\). Label the remaining positions, also in increasing order, by these binary columns encoded as integers:

```text
98856,41328,126411,106563,22849,22935,73655,123709,72731,24734,101457,38864,119647,39165,74610,111147,95629,61203,20104,71641,38278,95636,58495,129650,42393,78814
```

All 43 translated column sets have rank 17. Thus even for this survivor the exact maximum is \(2^{26}=67,108,864\), not a strict improvement over the star.
