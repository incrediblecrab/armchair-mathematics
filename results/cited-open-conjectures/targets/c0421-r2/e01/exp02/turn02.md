REPORT:

**The top-row hypothesis matched exactly, but no counterexample to Conjecture 1.7 was found.** For every one of the 279 primes \(3<p\le4000\) with \(p\equiv3,7\pmod8\), at least one nonresidue survived all rows \(0\le r\le n=(p-1)/2\). For \(p\ge100\), the smallest surviving fraction was \(68/141\) in class \(3\) and \(23/51\) in class \(7\).

I evaluated every nonresidue using \(Q_0(c)=Q_1(c)=1\) and the exact recurrence
\[
(r+1)Q_{r+1}(c)=(2r+1)c^{r\bmod2}Q_r(c)-rQ_{r-1}(c)\pmod p.
\]
Independently, I enumerated the rational Deuring roots and their orbits, mapped them by \(c=(1+\lambda)^2/(4\lambda)\), and computed \(h(-p)\) by counting reduced quadratic forms. For every prime, the mapped nonresidues agreed **as a set** with the directly computed roots of \(Q_n\) among nonresidues.

| \(p\bmod8\) | Primes | Generic orbits; hits per orbit | Exceptional hits per prime | Top-row hits | Previously unhit | Final survivors / nonresidues |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 140 | 673; 3 each | 1 | 2,159 | 1,243 | 74,774 / 129,784 |
| 7 | 139 | 2,024; 1 each | 0 | 2,024 | 1,116 | 73,641 / 128,053 |

A matched class-number example shows the distinction. Both \(p=59\) and \(p=23\) have \(h(-p)=3\). At \(p=59\), the top row hits \(\{24,38,55,56\}\), but only two are new; the nonresidue \(c=2\) has \(\prod_{r=0}^{29}Q_r(2)\equiv30\pmod{59}\). At \(p=23\), the top row hits only \(\{20\}\); the nonresidue \(c=5\) has \(\prod_{r=0}^{11}Q_r(5)\equiv3\pmod{23}\).

Thus \(2z_n+1=3h(-p)\) in class \(3\) and \(2z_n+1=h(-p)\) in class \(7\) throughout the test. **Class \(3\) is a justified target at comparable \(L\)-values, but the advantage is specific to the last row.** In aggregate that row newly eliminated less than \(1\%\) of all nonresidues in either class. The full-row evidence favors the conjecture, not a counterexample.
