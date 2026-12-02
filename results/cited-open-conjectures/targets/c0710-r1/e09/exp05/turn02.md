REPORT:

No counterexample at \(N=77\) in either proposed primitive family. For both cores, every 77-term window with a repeated square-index gap \(h\le6\) contained **exactly three squares**: the two pairs always overlapped. A window with 15 squares must have such a repeat, since otherwise its 14 successive gaps would span at least \(1+2+3+4+5+6+8\cdot7=77>76\). Thus neither family can beat \(Q(77;24,1)=14\), with no cutoff on \(P\).

| Core \(C\) | Discriminants tested | Valid placements | Distinct \(P\) | Containing windows, with multiplicity | Maximum hits in those windows |
|---:|---:|---:|---:|---:|---:|
| 2,042,040 | 3,535,680 | 33 | 24 | 2,363 | 3 |
| 38,798,760 | 14,198,400 | 38 | 32 | 2,702 | 3 |

For a gap \(y^2-x^2=hCP\), the half-factors \((y-x)/2,(y+x)/2\) are coprime: a common prime would divide \(x\) and \(hCP\), but every prime of \(h\) divides \(C\) and \(\gcd(x,CP)=1\). Hence \(x=|uP-v|\) for an ordered coprime split \(uv=hC/4\). For each pair of distinct splits and each \(1\le t\le76-h\), I solved
\[
(u_2^2-u_1^2)P^2+v_2^2-v_1^2=\pm tCP
\]
by integer discriminant and divisibility tests, retained prime powers coprime to \(C\), and checked every containing window by exact integer square roots.

Explicit three-hit witnesses \((P,q,a)\) are \((19,38798760,3659569)\) and \((23,892371480,4157521)\). Both have square indices exactly \(0,3,6\), with roots \((1913,10957,15377)\) and \((2039,51781,73201)\), respectively. These two families are exhausted as sources of a counterexample at 77; the unrestricted conjecture remains undecided.
