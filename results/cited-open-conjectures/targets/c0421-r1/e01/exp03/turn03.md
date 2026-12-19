REPORT:

**No counterexample was found among the 259 primes \(p\equiv3\pmod8\) up to \(8192\).** At every tested prime, the class \(z^{2h}=-1\) alone contained a surviving nonresidue. Even counting repeated hits, this class never had enough hits to cover its \(h=(p+1)/4\) candidates.

| Inverse-pair class | Candidates across all tested primes | Total row hits | Distinct candidates hit | Survivors |
|---|---:|---:|---:|---:|
| \(z^h=1\) | 121691 | 67007 | 51472 | 70219 |
| \(z^h=-1\) | 121691 | 69044 | 52642 | 69049 |
| \(z^{2h}=-1\) | 243641 | 125739 | 98127 | 145514 |

The third class came closest to exhaustion at **\(p=139\)**: its 35 candidates received 26 hits, but only 19 distinct candidates were hit, leaving 16 survivors. One explicit survivor is \(c=10\), with the exact certificate
\[
10^{69}\equiv138\equiv-1\pmod{139},\qquad
\prod_{r=0}^{69}Q_r(10)\equiv81\pmod{139}.
\]
The product can be rebuilt from \(Q_0=Q_1=1\) using \((r+1)Q_{r+1}(c)=(2r+1)c^{r\bmod2}Q_r(c)-rQ_{r-1}(c)\). For \(p\le83\), direct polynomial gcd division by the \(H_r\) also matched every factor removed in the inverse-pair count.

The split looks **promising for proving survival, not for finding a counterexample**. Its independent advantage remains untested by these data: even *globally*, total row hits never reached the candidate count (maximum \(33/41\), at \(p=83\)). The evidence favors the conjecture on this progression but does not prove it.
