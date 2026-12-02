REPORT:

**No counterexample exists for \(p=11\) or \(p=13\).** Exhausting both seed families gives lower bounds of 12 and 14 directions, respectively, for nonplanar sets of \(p\) points.

| \(p\) | Collinear-triple seeds exhausted | Parallel-secant seeds exhausted | Deepest search node | Size-\(p\) survivors |
|---:|---:|---:|---:|---:|
| 11 | 9 | 10 | 6 points | 0 |
| 13 | 11 | 12 | 8 points | 0 |

The seeds cover every possible violation: \(\binom p2>p\), so at most \(p\) directions forces two pairs to share a direction. Their secants either lie on one line, giving a collinear triple, or lie on distinct parallel lines. Nonplanarity supplies the remaining points of an affine frame in either case.

The search normalized each difference by its first nonzero coordinate and extended each seed in lexicographic order. It discarded a point only when adding it exceeded \(p\) directions, and stopped a branch when too few eligible points remained to reach size \(p\). At \(p=13\), every eight-direction seed initially admitted all \(13^3-5=2192\) remaining points individually, yet no branch reached nine points after pruning. The counterexample search is therefore closed for these two primes; the result supports the conjecture but does not settle it for other primes.
