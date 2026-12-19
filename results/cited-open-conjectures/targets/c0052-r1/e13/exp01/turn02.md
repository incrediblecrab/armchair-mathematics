REPORT:

**No counterexample: every admissible degree-six row for \(M=(2h,2u+\beta)\) has six distinct negative zeros.** This holds for both parities, all \(h\ge1\), \(2u+\beta\ge1\), and \(i=h+u-6\ge0\). It rules out this family as a source of counterexamples, not the general conjecture.

The crossover changes the scale of the cubic \(\Gamma(z)=\sum_{j=0}^3g_jz^j\), but not its limiting shape. For every fixed \(\lambda>0\), along \(u=\lfloor\lambda h^3\rfloor\), the exact leading terms give:

| \(\beta\) | \(\displaystyle\lim_{h\to\infty}\Gamma(z)/g_0\) | \(\displaystyle\lim_{h\to\infty}\operatorname{disc}(\Gamma)/g_0^4\) | Leading power of \(h\) in the discriminant |
|---|---|---:|---:|
| 0 | \(1+60z+240z^2+64z^3\) | \(27\cdot2^{22}\) | 196 |
| 1 | \(1+20z+48z^2+\tfrac{64}{7}z^3\) | \(2^{24}/49\) | 232 |

**Exact certificate for finite parameters.** Put \(D=6+\beta\). Extracting \([\epsilon^{2D}](B_{2u+\beta}B_{2h}x)(1,\epsilon v,\epsilon)\) gives \(v^\beta\widehat S_{M,i}(v^2)\). Only prefix grades \(1\le k\le\min(h,D)\) contribute. The prefix binomial extraction has \(h\)-degree at most \(3k-2\); with \(\ell=D-k\), the suffix kernel has degrees at most \(\ell\) in \(h\) and \(2D+\ell-1\) in \(u\). Thus each \(g_j\) has degree at most \(3D-2\) per variable on a fixed-grade domain, and its cubic discriminant \(\Delta\) has degree at most \(4(3D-2)\). These bounds determine how many forward differences suffice; positivity was not inferred from point sampling.

The table counts **strictly positive** binomial-basis coefficients. Each pair gives the count for an individual \(g_j\) and for \(\Delta\), respectively. All four \(g_j\) had the indicated count; there were **no negative coefficients**, and every constant coefficient was positive.

| \(\beta\) | Difference order through | Each fixed-\(h\) strip \(1\le h<D\) | Quadrant \(h\ge D\) |
|---|---:|---:|---:|
| 0 | 64 | \((17,65)\) | \((244,3595)\) |
| 1 | 76 | \((20,77)\) | \((337,5029)\) |

The strips start at \(u=\max(1-\beta,6-h)\); the quadrant differences start at \((h,u)=(D,1-\beta)\). Hence \(g_0,g_1,g_2,g_3,\Delta>0\) at **every admissible integer pair**. The cubic therefore has three distinct real zeros, all negative. Each lifts to two distinct negative reciprocal zeros of the row under \(z=t/(1+t)^2\). There are no degree drops or zero-discriminant cases.

For a reproducible instance, \(M=(4,16)\), \(i=4\), gives ascending row coefficients
\[
(1646073,\ 149903028,\ 1348187445,\ 2669025744,\ 1348187445,\ 149903028,\ 1646073).
\]
Its squarefree degree is \(6\), and its Sturm variations at \((-\infty,+\infty)\) are \((6,0)\): exact deficit \(0\).
