REPORT:

**UNSAT: the weighted \(13\times10\) sign-matrix hypothesis is true.** In fact, after sorting the columns by decreasing weight, two disjoint row pairs have constant relative signs on columns \(1,2\) and some three of columns \(3,\ldots,7\). Every such set carries at least half the total weight: even the lightest choice, \(\{1,2,5,6,7\}\), dominates its complement \(\{3,4,8,9,10\}\) coordinate by coordinate.

Flip each row to make column 1 positive; this preserves constancy of relative signs. Split the rows by column 2. Within each class, record the five-bit words on columns \(3,\ldots,7\). For any triple \(T\) of those coordinates, a projection bin of occupancy \(k\) supplies \(\lfloor k/2\rfloor\) disjoint pairs. A countermodel can therefore have at most one such pair across both classes for each \(T\).

The exact enumeration below permits repeated words. Translating all words in a class by one of its members preserves collisions, so it suffices to enumerate multisets containing zero.

| Class size | Multisets with at most one disjoint pair on each triple | Number of triples having a pair |
|---:|---:|---:|
| 6 | 9,951 | 4–10 |
| 7 | 301 | exactly 10 |
| 8 | 0 | — |

No class can have size 8 or larger, since any eight of its rows would already violate a constraint. Thus the split must be \(7+6\). The seven-row class supplies a pair on **every** triple; the six-row class supplies a pair on at least four. On any of those four triples the two pairs are disjoint because they come from different classes. This rules out every countermodel, including for tied or irrational weights.

Independently runnable certificate checker:

```python
from collections import Counter
from itertools import combinations

triples = [sum(t) for t in combinations((1, 2, 4, 8, 16), 3)]
marks = [tuple(1 << (x & t) for t in triples) for x in range(32)]
hist = Counter()

def visit(n, least, odd, paired):
    if n >= 6:
        hist[n, paired.bit_count()] += 1
    if n == 8:
        return
    for x in range(least, 32):
        m = marks[x]
        # Adding x to an odd bin creates one more disjoint pair.
        new = sum(1 << j for j in range(10) if odd[j] & m[j])
        if not (new & paired):
            visit(n + 1, x, tuple(a ^ b for a, b in zip(odd, m)), paired | new)

visit(1, 0, marks[0], 0)
assert hist == {
    (6, 4): 150, (6, 5): 612, (6, 6): 540, (6, 7): 960,
    (6, 8): 1890, (6, 9): 1440, (6, 10): 4359, (7, 10): 301,
}
```

With weights \(\log B_j\), the certified set gives \(D=2\prod_{j\in C}B_j\) with \(D^2\ge 4\prod_j B_j=G\). Combined with the \(N=57\) pair test reported in the research log, this excludes the nine-odd-prime tier without a prime-size cutoff: a winner would need at least ten distinct odd prime factors and \(G\ge802{,}241{,}960{,}520\). **No counterexample to the squares conjecture was found; the unrestricted equality remains unsettled.**
