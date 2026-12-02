REPORT:

**No counterexample survived a one-bit insertion or deletion.** The edits produced 30 distinct prime-length necklaces. In all 30 cases, the first-occurrence word and its true successor differed in exactly one bit **without rotation**, satisfying the stronger conjecture.

Exhaustive enumeration of the 58 nonconstant necklaces at \(n=9\) and 2,190 at \(n=15\) recovered the following complete list of nonadjacent consecutive pairs. Each triple is \((r,v,d)\): the words are \(g(r),g(v)\), and \(d\) is the minimum Hamming distance over rotations.

- \(n=9\): \((113,146,3)\).
- \(n=15\): \((1985,2114,3)\), \((5957,6342,3)\), \((7281,9362,5)\), \((9929,10570,3)\).

For each edited predecessor of rank \(r\), I computed the least later one-flip neighbor rank \(b\). **All 30 open-interval SAT queries were UNSAT.** Independently, the exact count \(C(t)\) of indexed nonconstant words whose rotations all have rank at least \(t\) gave \(C(r+1)=C(b)\) in every case. Thus no first occurrence lies strictly between \(r\) and \(b\), so \(b\) is the true successor rank.

| Prime length | Raw edits | Distinct necklaces | Largest gap: ranks \((r,b)\) | Skipped ranks | \(C(r+1)=C(b)\) for that gap |
|---:|---:|---:|---|---:|---:|
| 53 | 54 | 2 | (1751399855088526, 1751399855088529) | 2 | 2744341774334 |
| 59 | 240 | 10 | (169226167816345910, 169226167816345929) | 18 | 383109734942 |
| 61 | 488 | 18 | (691643724591323446, 691643724591323465) | 18 | 343491957578 |

The specified period-breaking family is exhausted: none of its composite failures persists at prime length. This supports the conjecture on these seeds, not on all necklaces at the three prime lengths.
