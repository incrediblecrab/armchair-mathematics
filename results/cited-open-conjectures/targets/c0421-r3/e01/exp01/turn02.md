REPORT:
No counterexample was found among the 25 primes \(p=2m^2+1\) with \(2\le m\le160\). At the full cutoff \(n=m^2\), at least \(4/9\) of the nonresidues survived in every case. The minimum was attained at \(m=6,\ p=73\), with 16 of 36 surviving.

At the boundary \(R=2m\), a cover is impossible for **every** prime in the family. The product \(F_R=\prod_{r=0}^R Q_r\) has degree \(n\) and \(F_R(1)=1\), so vanishing on all \(n\) nonresidues would force \(F_R=(Z^n+1)/2\). But differentiating at \(1\) gives
\[
F_R'(1)-\frac n2
=\sum_{r=0}^{2m}\left\lfloor\frac{r^2}{4}\right\rfloor
=\frac{m(m+1)(4m-1)}6
\equiv \binom m2\not\equiv0\pmod p.
\]
The congruence uses \(2m^2\equiv-1\pmod p\) and \(p>3\); the last inequality follows from \(0<\binom m2<p\).

For the full-cutoff computation, I evaluated \(B_r=r!Q_r\) at every nonresidue and recorded its first zero, if any. Across the 25 primes, **177,503** of **179,298** prime–nonresidue pairs survived the boundary. Later rows removed **70,803** distinct survivors, leaving **106,700** at the full cutoff.

For the largest case, \(m=156,\ p=48673\), exactly 24,184 nonresidues survived row 312 and 14,441 survived row 24,336. The least full survivor was \(c=20\), independently certified by the unscaled Legendre recurrence:
\[
20^{24336}\equiv-1,\qquad
\prod_{r=0}^{24336}Q_r(20)\equiv16656\pmod{48673}.
\]
Thus the boundary cannot produce a counterexample, and the later rows in this search support Conjecture 1.7 without settling it.
