REPORT:

The six-prime hypothesis is confirmed at both lengths: no primitive step with exactly six distinct prime factors gives 13 squares in span 56 or 14 in span 69. The benchmark \(1+24i\) gives 12 and 13 squares, respectively. Neither search produced a counterexample.

| Span \(H\) | Target | Weight-capped steps | Steps passing both inequalities | Steps with a coprime seed | Coprime pair seeds | Winning seeds |
|---:|---:|---:|---:|---:|---:|---:|
| 56 | 13 | 77,011 | 8,128 | 7,882 | 77,242 | 0 |
| 69 | 14 | 222,110 | 21,888 | 21,575 | 277,797 | 0 |

The search had no arbitrary cutoff on \(q\). Any target window forces a pair of roots agreeing on the three largest-weight labels. For each retained step, the search enumerated every resulting difference \(t=m b w_1w_2w_3\) and index gap \(g\le H\) with \(t^2\le gq\), recovering the lower root as \(u=(gq/t-t)/2\). For each nonnegative integral \(u\) coprime to \(q\), modular square tests and exact integer square roots checked the possible windows containing the pair.

The largest count **among the seed windows** was five at both lengths: \(a=39601,\ q=120120\) gives roots \(199,529,2089,2201,2531\) at zero-based indices \(0,2,36,40,53\). Five is not a claimed maximum over all six-prime windows; the pruning is exhaustive for the winning targets. Combined with the supplied exclusion for at most five primes, any counterexample at \(N=57\) or \(N=70\) now requires **at least seven distinct primes in its normalized step**. The general conjecture remains unresolved.
