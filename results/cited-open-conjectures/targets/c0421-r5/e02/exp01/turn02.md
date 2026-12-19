REPORT:

**Every one of the 1,027 odd primes \(p\le8192\) satisfied \(I<m=(p-1)/2\).** The unique maximum was \(I/m=26/30=13/15\) at \(p=61\), followed by \(66/78=11/13\) at \(p=157\) and \(33/41\) at \(p=83\). There was no prime with \(I\ge m\), and no counterexample to Conjecture 1.7 in this range.

For each \(c^m=-1\bmod p\), I counted every zero through row \(m\) using \(A_r=r!Q_r(c)\); since \(r! \ne 0\bmod p\), this counts exactly the requested hits. Across all primes, there were **1,054,723 hits** among 1,953,806 pairs \((p,c)\), and **1,139,374 pairs survived** with no hits. The smallest survivor fraction was \(2/6=1/3\), attained at \(p=13\).

At the extremal prime \(p=61\), the numbers of nonresidues hit exactly \(0,1,2,3,4\) times were \(14,9,5,1,1\), respectively. Thus 26 hits eliminated only 16 of the 30 nonresidues. An independently checked survivor is \(c=6\): the explicit Legendre coefficient formula gives
\[
6^{30}\equiv-1\pmod{61},\qquad \prod_{r=0}^{30}Q_r(6)\equiv45\pmod{61}.
\]

The stronger incidence bound remains promising: the maximum \(I/m\) in the successive ranges \(3\!:\!128,\ 129\!:\!512,\ 513\!:\!2048,\ 2049\!:\!8192\) decreased from \(13/15\) to \(11/13\), \(123/175\), and \(109/174\). This verifies both the bound and the conjecture through 8192, not for all primes.
