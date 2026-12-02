REPORT:
**No counterexample in the specified family.** All 2,542 distinct prime-length necklaces obtained by the prescribed edits, including the optional extra flip, have a true successor whose **first-occurrence word** differs in exactly one bit. This also establishes adjacency in \(Q_n\) for every tested pair.

Exhaustive enumeration at the seed lengths gave exactly these nonadjacent pairs. The predecessor is the listed root repeated to length \(n\); distance is the minimum over rotations.

| \(n\) | Shortest root | Predecessor rank | Successor rank | Distance |
|---:|:---|---:|---:|---:|
| 9 | `001` | 113 | 146 | 3 |
| 15 | `00001` | 1985 | 2114 | 3 |
| 15 | `00111` | 5957 | 6342 | 3 |
| 15 | `001` | 7281 | 9362 | 5 |
| 15 | `01101` | 9929 | 10570 | 3 |

For each edited necklace of rank \(a\), I computed the least later nonconstant one-flip neighbor rank \(h\). I then checked every integer \(a<t<h\) for \(C(g(t))=t\). **None passed**, so \(h\) was the actual successor rank, not merely the next tested rank.

| Prime \(n\) | Distinct after insertion/deletion | Pool including optional flip | True successors at first-word distance 1 | Largest \(h-a\) |
|---:|---:|---:|---:|---:|
| 53 | 14 | 704 | 704 | 3,558,803 |
| 59 | 14 | 788 | 788 | 619 |
| 61 | 18 | 1,050 | 1,050 | 619 |

For example, deleting the final `1` from \((001)^{18}\) gives a length-53 necklace of rank \(500399958596721\). Its successor has rank \(500399958596722\); the first-occurrence words differ at position 52, counting from the left. The periodic exception does not survive anywhere in this perturbation family. That rules out the proposed route at these three primes, not counterexamples elsewhere.
