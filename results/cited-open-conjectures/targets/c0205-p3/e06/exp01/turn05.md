REPORT:

**No counterexample exists at order 13 for \(k=3,4,5\).** The pruned enumeration covered every core that could admit a joint-free matching, including every possible one-entry extension for \(k=3\). No branch reached a full matrix requiring a matching test.

| \(k\) | Doubly slack vertices \(p\) | Inequivalent block prefixes tested | Survived |
|---:|---:|---:|---:|
| 5 | 0 | 693 | 0 |
| 4 | 0 | 4,860 | 0 |
| 3 | 0 | 6,348 | 0 |
| 3 | 1 | 2,422 | 0 |

These are prefix counts, not counts of all minimal rectangle-hitting matrices. The enumeration generated the heavy forest and the tight-row–tight-column block up to independent row and column permutations. A prefix was discarded only when no completion could supply the required sole-entry rectangles.

For \(k=5\), there is also a short arithmetic check. Each of the 12 heavy edges needs a sole-entry rectangle whose side sizes sum to 9. That requires **7 zero uses per edge**: the other selected rows give zeros in its column, and the other selected columns give zeros in its row. By Lemma 2.1, witnesses sharing a head cannot reuse a column zero, and witnesses sharing a tail cannot reuse a row zero. Thus 84 uses are required. The 13 slack lines supply only \(13(13-5-1)-2(7)=77\), counting row and column uses separately.

The closest case was \(k=3,p=1\): 108 zero uses were required and 112 were available. Of its 2,422 forests, 1,386 failed because of an isolated vertex, 316 because of an isolated edge, 87 exceeded a mixed-block zero budget, and the remaining 633 had incompatible witnesses at a shared endpoint. This failure held even before fixing the distinguished matched entry, so adding one entry cannot rescue a core.

The order-13 hypothesis is exhausted. This supports the proposed joint-vertex conclusion at that order; it does not settle the general question for \(k\ge3\) or challenge the \(k=2\) theorem.
