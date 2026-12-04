REPORT:

**No counterexample.** The exact computation rules out the stated elliptic-quadric family for every prime power \(q\) and every integral parameter choice. It also rules out every positive integral multiple of a coordinate-flag direction with \(0\le b_i\le5\), for every \(q\), with no cutoff on \(a\). Coordinate-flag directions with larger primitive point weights remain open.

The sign test used \(Q_D(t)=-6\chi_M([L_{-tD}])\). Writing \(h_\ell=a-\sum_{p\in\ell}b_p\), the point-then-line blowup in (1.3) gives
\[
\frac{Q_D(t)}6=
\binom{ta-1}{3}-\sum_p\binom{tb_p}{3}
-\sum_\ell\left[(t h_\ell-1)\binom{tc_\ell}{2}
                  +2q\binom{tc_\ell+1}{3}\right].
\]
Here \([t^3]Q_D(t)=\deg_M(D^3)\). The search used **necessary** nef inequalities, including \(h_\ell+qc_\ell\ge0\) and \(\sum_{\ell:\,p\in\ell\subset A}c_\ell\le b_p\) for each point \(p\) in a plane \(A\). Thus excluding a negative value on the screened region excludes one on the nef locus; it does not assume the screen proves nefness.

**Elliptic quadric.** For \(q=2\), the flag inequalities force \(0\le\delta=v/u-1\le1/2\) when \(u>0\), and
\[
\deg_M(D^3)/u^3\le \tfrac{15}{2}\delta^2(3\delta-2)\le0.
\]
There is no big candidate. For every prime power \(3\le q<48\), rational interval bounds certified positivity on the entire positive-volume region, with zero unresolved boxes. The bounds include half-integral \(u\) for odd \(q\): even at \(q=3\), the normalized polynomial \(Q_{D/u}(s)\) was bounded below by \(1451/16384>0\) for all \(s\ge1/2\). Symbolic coefficient bounds covered all \(q\ge48\) without a height cutoff.

**Coordinate flags.** For \(q=2,3,4,5\), the cubic test checked 48,459 primitive positive-volume cases before certifying the remaining \(a\)-tails. For \(q\ge7\), the pencil inequalities force every line weight except \(c_{12}\) to vanish when \(\max b_i\le5\); all 3,276 remaining weight profiles were resolved. None had \(Q_D(t)<0\) at a positive integer. The integer distinction matters even for \(D=\alpha\): \(Q_\alpha(t)=(t-1)(t-2)(t-3)\) is negative between 2 and 3, but its minimum on positive integers is exactly zero.

These results support the conjecture within the tested patterns, not for arbitrary matroids or divisors.
