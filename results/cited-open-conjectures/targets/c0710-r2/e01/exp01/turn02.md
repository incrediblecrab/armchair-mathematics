REPORT:
No primitive translate with common difference \(24\) beats \(Q(N;24,1)\). The exact minimum index span for \(k\ge2\) squares is \(T_k\), attained by the benchmark. This rules out the proposed counterexample family, not other common differences.

The only unit square residue modulo \(24\) is \(1\), and its positive roots are \(6t+1,6t+5\) for \(t\ge0\). For a fixed first root, taking the next \(k-1\) consecutive roots minimizes the span \(H=(x_k^2-x_1^2)/24\). Exact symbolic computation gives:

| Square count | Benchmark span \(T_k\) | \(H-T_k\), first root \(6t+1\) | \(H-T_k\), first root \(6t+5\) |
|---|---:|---:|---:|
| \(k=2j\) | \(j(3j-1)/2\) | \(t(3j-1)\) | \(j-1+t(3j-2)\) |
| \(k=2j+1\) | \(j(3j+1)/2\) | \(3jt\) | \(2j+3jt\) |

All excesses are nonnegative for \(j\ge1\). At the first target, \(k=13\), the two earliest windows have spans \((37^2-1^2)/24=57\) and \((41^2-5^2)/24=69\). A progression of 57 terms permits a span of only 56, so no primitive translate fits 13 squares there. The benchmark first fits 13 at 58 terms.
