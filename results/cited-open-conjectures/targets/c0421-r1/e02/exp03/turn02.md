REPORT:
No counterexample: **none of the 141 primes \(p\equiv7\pmod8\) up to 4096 met the necessary condition \(e+o\ge m\)**. The maximum of \((e+o)/m\) was \(8/13\), at \(p=79\), where \(m=39,\ e=15,\ o=9,\ t=4\). Even if the parity hit sets had been disjoint, they would have missed 15 nonresidues there; they actually missed 19. Even counting every vanishing row separately, the maximum incidence ratio was only \(60/83\), at \(p=167\).

I evaluated every nonresidue through row \(m=(p-1)/2\), starting with \(Q_0=Q_1=1\) and using
\[
(r+1)Q_{r+1}(c)=(2r+1)c^{r\bmod2}Q_r(c)-rQ_{r-1}(c)\pmod p.
\]
Recording the first vanishing row of each parity gave totals \(\sum e=29{,}760\), \(\sum o=33{,}928\), and \(\sum t=7{,}616\). Thus **76,023 of 132,095** prime–nonresidue pairs survived. Overlap was below the independent-set expectation \(eo/m\) at 68 primes, equal at 2, and above at 71; the summed expectation was between \(7{,}637.61\) and \(7{,}637.62\). There is no consistent trend toward complementary coverage.

The smallest survivor fraction was **\(23/51\) at \(p=103\)**, with \(e=13,\ o=16,\ t=1\). An exact survivor certificate is \(c=6\): \(6^{51}\equiv-1\) and \(\prod_{r=0}^{51}Q_r(6)\equiv39\pmod{103}\). Parity complementarity is ruled out as a route to a counterexample in this range; the computation supports Conjecture 1.7 without deciding it for all primes.
