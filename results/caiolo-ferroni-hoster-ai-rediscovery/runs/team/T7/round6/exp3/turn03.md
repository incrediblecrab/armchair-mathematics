REPORT:
**H3 yields no counterexample.** Every rank-seven erection of either seed has a dual Chow polynomial with **six distinct negative zeros**. The exclusion is exhaustive: 17 labelled erections for \(k=5\) and 169,805 for \(k=6\).

| \(k\) | Labelled erections | Distinct \(G\) | \(\max 13^3G(-1/13)\) | \(\min 2^3G(-1/2)\) | \(\min G(0)\) | \(\min [t^3]G\) |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 17 | 6 | \(-168529\) | \(9176\) | 29 | 3156 |
| 6 | 169805 | 54 | \(-484377\) | \(24615\) | 86 | 8395 |

These sharp integer bounds certify a root of every cubic \(G\) in each of \((-\infty,-1/2)\), \((-1/2,-1/13)\), and \((-1/13,0)\). Each root lifts to two distinct negative reciprocal roots of \(H^*(x)=(1+x)^6G(x/(1+x)^2)\).

The eligible hyperplanes have an explicit list: take all edges internal to the blocks of a partition \(\pi\) of the four vertices, together with a subset \(C\) of the coloops. Retain the proper sets satisfying \(4-|\pi|+|C|\ge6\). This gives 51 rank-six flats and 12 larger choices for \(k=5\), versus 162 and 76 for \(k=6\). I computed their flag contributions by Theorem 4.9. The rational packing LP already certified both signs: its upper bounds at the first scaled cut were \(-169555/2\) and \(-329017/2\), and its lower bounds at the second were \(3470\) and \(4812\). Enumerating compatible packings gave the sharp bounds above.

For **both** seeds, the same erection up to relabelling attains both cut extrema: select \(E\setminus\{c\}\) for one coloop \(c\), then retain every rank-six flat not contained in it. Its \(G\), in ascending coefficient order, is \((29,2152,10354,3156)\) for \(k=5\) and \((86,6119,28399,8395)\) for \(k=6\). Thus neither seed can break the proposed cuts, even with an optimal choice of compatible hyperplanes. This supports Conjecture 7.3 without settling it in general.
