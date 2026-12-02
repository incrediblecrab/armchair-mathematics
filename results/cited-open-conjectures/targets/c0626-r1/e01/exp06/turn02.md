REPORT:
**The two-block construction cannot yield a counterexample.** Every admissible exponent, block split, and \(h\) admits an explicit \(3n\)-term zero sum.

Select \(A=B=1\) and \(C=n/2+3\), within the available multiplicities for every \(0\le h<n/4\). Across the \(r\) axes, regardless of block, select the following numbers \(x,y\) of positive and negative basis terms:

| \(x\) | \(y\) | Number of axes |
|---:|---:|---:|
| 0 | 3 | \((n-2)/6\) |
| 2 | 1 | \(n/4+2\) |
| 3 | 2 | \(n/4-2\) |

These multiplicities are nonnegative integers summing to \(r=(2n-1)/3\). Every row has \(x-y\equiv1\pmod4\), while the additions contribute \(2A+B\equiv2A-C\equiv-1\pmod4\) on the first and second blocks respectively. Thus every \(C_4\) coordinate vanishes. The table gives \(X=5n/4-2\) and \(Y=5n/4-3\), so the selected length is exactly \(X+Y+A+B+C=3n\). The last-coordinate sum is
\[
(n/2)A+(n/4)(X+B)+Y+C=n(5n/16+2),
\]
a multiple of \(n\) since \(16\mid n\).

At \(n=32\), exact enumeration weighted by indexed choices found \(N_{96}>0\) in **all 160** parameter pairs. The minimum was \(1312287191425196655007815920401915761243\), at first-block size \(20\) and \(h=6\). The uniform certificate rules out the entire proposed family, not the conjecture.
