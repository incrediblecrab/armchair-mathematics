REPORT:

**No counterexample: this family has \(N_3=0\) but \(N_{3r}>0\) for every even \(r\ge4\).** At the first tuple \((r,k,q)=(4,4,3)\), the 20-term sequence has exactly **1,242** indexed 12-term zero sums: 138 using no origins, 528 using one, and 576 using both.

**Certificate for every rank.** Start with both copies of every singleton and every cycle edge, using no origins or antipodal edges. These \(4r\) terms have integer coordinate sum \(6\) at each vertex. Choose \(j\in\{0,2\}\) so that \(\ell=(r+j)/4\) is integral. On each of \(\ell\) disjoint cycle edges, remove both edge copies and one singleton copy at each endpoint. Each affected coordinate drops by exactly \(3\). Adding \(j\) origins gives length \(4r-4\ell+j=3r\) and sum zero modulo \(3\).

Counting all size-\(\ell\) matchings of the cycle and the four indexed singleton choices per removed edge gives
\[
N_{3r}\ \ge\ \frac{r}{r-\ell}\binom{r-\ell}{\ell}4^\ell>0.
\]
In contrast, three binary vectors can sum to zero modulo \(3\) only if they agree in every coordinate. No type occurs three times, so \(N_3=0\) exactly.

The full indexed counts below use the forced singleton multiplicities and binomial weights, not just the matching lower bound. Direct edge-count enumeration agreed with the transfer computation at every subsequence length for \(r=4,6,8\).

| \(r\) | \(N_{3r}\) |
|---:|---:|
| 4 | 1,242 |
| 6 | 93,943 |
| 8 | 8,379,865 |
| 10 | 689,332,131 |
| 12 | 59,305,641,761 |
| 14 | 5,116,510,253,821 |
| 16 | 445,678,542,316,726 |
| 18 | 39,122,045,954,678,479 |
| 20 | 3,453,464,290,483,783,293 |
| 24 | 27,302,443,461,925,820,519,773 |
| 32 | 1,773,019,644,895,799,633,022,483,181,111 |

The counts grow throughout the tested ranks, but it is the explicit witness—not extrapolation—that rules out this entire family. Conjecture 1.1 remains undecided by this test.
