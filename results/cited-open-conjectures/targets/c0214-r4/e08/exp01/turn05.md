REPORT:

**No counterexample.** For both proposed cores, every northeast ribbon has strictly positive slope, at **every length**. The slope depends only on the numbers \(e,h\) of east and north steps, not on their order. Thus rearranging unequal runs cannot produce a negative slope that a two-run word with the same counts misses.

The exact certificate is
\[
[t]P_{C,w}(t)=\int_0^1 x^e(1-x)^h H_C(x)\,dx.
\]

| Core \(C\) | Computed \(H_C(x)\) | Minimum slope at length 14 |
|---|---|---:|
| \((4,3,1)/(2)\) | \(2x^2(1-x)^2\) | \(1/461890\) |
| \((5,4,2,1)/(2)\) | \(2x^3(1-x)^3\bigl(1+x+2x(1-x)\bigr)\) | \(1/980628\) |

Both integrands are positive on \(0<x<1\). Direct filling-count interpolation agreed with the integral on all **65,534** core–word pairs through length 14 and all **56** longer tests, reaching length 64. For each core, the length-14 minimum was attained precisely by the \(\binom{14}{7}=3432\) balanced words.

**Why the certificate covers untested lengths.** Let \(c_{k,s}\) count chains of \(k\) strict inclusions from the empty to the full core ideal in which the tip enters at step \(s\). Choosing the distinct filling values shows that the count with tip value \(u+1\) in the alphabet \(1,\ldots,t\) is
\[
f(t,u)=\sum_{k,s}c_{k,s}\binom{u}{s-1}\binom{t-1-u}{k-s}.
\]
Expand \(f(0,u)\) in the basis \(\binom uj\) and replace each \(\binom uj\) by \((x-1)^j\). This gives the tabulated \(H_C\). Since \(\sum_{u=0}^{t-1}\binom uj=\binom{t}{j+1}\), taking the slope of the total count is exactly integration of this transform over \([0,1]\). An inclusive east prefix sum sends \(\binom uj\) to \(\binom uj+\binom u{j+1}\); a north suffix sum at \(t=0\) sends it to \(-\binom u{j+1}\). Hence each east step multiplies the transform by \(x\), and each north step by \(1-x\).

The broader exact check found nonnegative, nonzero density coefficients in the basis \(x^i(1-x)^{n-1-i}\) for **all 143,451 connected cores** of outer width at most 10 retaining their top-right cell; all 83,788 disconnected cases had zero density. This also rules out negative **higher** coefficients for arbitrary ribbons on those cores: a connected subinterval lies in the core, lies in the ribbon, or meets the core at the tip and includes a ribbon prefix. Each therefore has positive slope, while disconnected subintervals have zero slope. The log-zeta criterion then gives nonnegativity in every degree.

The ribbon hypothesis is ruled out for these cores, not merely unsupported by a finite word search. The evidence favors the conjecture; arbitrary-width cores remain unresolved.
