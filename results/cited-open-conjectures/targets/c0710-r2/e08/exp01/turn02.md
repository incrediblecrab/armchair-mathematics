REPORT:
**Exactly seven distinct primes are exhaustively excluded at both targets.** No primitive progression had 13 squares in 57 terms or 14 squares in 70 terms. Together with the earlier exclusions, any counterexample at either length must have at least eight distinct primes in its normalized step.

| Terms | Target | Steps with \(w_1\le 2H\) | Primitive seed-pair occurrences | Winning occurrences |
|---:|---:|---:|---:|---:|
| 57 | 13 | 10,298,020 | 2,053,990 | 0 |
| 70 | 14 | 34,998,408 | 8,336,441 | 0 |

The step cap is necessary, not an arbitrary cutoff: the label argument forces a pair with sum or difference \(z=mbB\), where \(m b^2 w_1P\le 2Hq\) and \(q\le b^2P\), hence \(mw_1\le 2H\). The enumeration covered all 15 choices of omitted weights, subject to the necessary width bounds. For each admissible index gap \(g\), it reconstructed the roots \(\lvert z-gq/z\rvert/2\) and \((z+gq/z)/2\), then tested the containing windows using exact square checks.

The largest counts **among the searched seed windows** were 4 and 5, not global seven-prime maxima. Witnesses were \(11765090089+3852278976i\) at indices \(0,22,45,50\) for \(0\le i\le56\), and \(328588129+16919760i\) at indices \(0,5,7,12,66\) for \(0\le i\le69\). The benchmark \(1+24i\) has 12 and 13 squares, respectively. The seven-prime counterexample hypothesis is dead at these two lengths; the unrestricted conjecture remains open.
