REPORT:
No counterexample was found among the 184 primes \(5<p\le12000\) with \(p\equiv5\pmod{24}\). The proposed three-row cover looks unpromising: it left at least \(5/7\) of the nonresidues untouched at every tested prime. Even after testing **all** rows \(0\le r\le m=(p-1)/2\), at least \(5/14\) survived at every prime. Both minima occurred at \(p=29\).

I evaluated \(A_r(c)=r!Q_r(c)\) at every nonresidue, starting with \(A_0=A_1=1\) and using
\[
A_{r+1}=(2r+1)c^{\,r\bmod2}A_r-r^2A_{r-1}\pmod p.
\]
Since \(r! \ne 0\bmod p\) throughout the range, each row’s zero count is exactly \(\deg\gcd(X^m+1,Q_r)\). The predicted endpoint hits \(2,-3\) occurred for every tested prime, but neither neighboring row ever hit more than **three** nonresidues. Across all primes, the terminal triple left **510,603 of 517,628** nonresidues; all rows together left **301,393**.

At the closest case, \(p=29\), an independent polynomial-gcd computation gave the nonresidue root sets of \(Q_{12},Q_{13},Q_{14}\) as \(\varnothing,\{27\},\{2,8,26\}\), respectively. The exact survivors after all rows were \(\{14,15,17,19,21\}\). For an explicit witness, \(14^{14}\equiv-1\pmod{29}\), and
\[
(Q_r(14))_{r=0}^{14}\equiv(1,1,6,19,26,20,18,8,13,11,17,4,12,6,10)\pmod{29}.
\]
The computation supports Conjecture 1.7 on the tested progression, without settling it in general.
