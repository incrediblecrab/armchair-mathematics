REPORT:

**No counterexample exists among the 2,244 primes \(5000<p\le50000\) with \(p\equiv3\pmod4\).** For every one, some \(c=-s^2\bmod p\) with \(1\le s\le12\) survived every row \(0\le r\le(p-1)/2\).

The numbers of primes hitting the first one, two, and three filter columns were **889, 353, and 149**, respectively. On the 17 held-out columns \(4\le s\le20\), those 149 primes hit **1040/2533 (41.06%)**, versus **1016/2533 (40.11%)** for failed-filter primes matched by proximity within the same class modulo 24, without replacement. The passing prime had more hits in 68 pairs, tied in 19, and had fewer in 62. The excess of just **0.95 percentage points** gives little reason to extend this filter as a counterexample search.

For the exact test, I used \(h_r=r!Q_r(c)\), starting with \(h_0=h_1=1\) and iterating
\[
h_{r+1}=(2r+1)c^{r\bmod2}h_r-r^2h_{r-1}\pmod p.
\]
Since \(r! \not\equiv0\pmod p\) throughout the range, each zero gives a vanishing row. For each prime I separately certified a survivor using the unscaled recurrence, checking \(c^{(p-1)/2}=-1\) and a nonzero product of all \(Q_r(c)\) modulo \(p\).

The longest initial run of hits occurred at **\(p=10211\)**: all \(s=1,\ldots,11\) were hit, but \(s=12\) gives \(c=10067\), with
\[
10067^{5105}\equiv-1,\qquad \prod_{r=0}^{5105}Q_r(10067)\equiv9906\pmod{10211}.
\]
Thus even this prime satisfies Conjecture 1.7. The computation settles the tested family, not the conjecture outside it.
