REPORT:

No counterexample was found among the 71 primes \(p\equiv29\pmod{120}\) through \(20{,}000\). All four predicted nonresidues were hit in their stated rows, but \(3/4\) and \(2\) were **both new hits** at \(r=n=(p-1)/2\) for only 24 primes. The endpoint never exhausted the survivors.

The closest case was \(p=29\). Seven nonresidues survived through \(r=13\), and \(\gcd(U,Q_{14})=(Z-8)(Z-26)\) removed just two. The five final survivors were \(14,15,17,19,21\). An exact witness is \(c=14\):
\[
14^{14}\equiv-1\pmod{29},\qquad \prod_{r=0}^{14}Q_r(14)\equiv6\pmod{29}.
\]
Thus even the largest observed fraction removed at the endpoint was only \(2/7\).

I computed the gcd degree by enumerating the nonresidues and recording the first zero of \(B_r(c)=r!Q_r(c)\). Since \(r! \ne 0\bmod p\) throughout the range, \(\deg\gcd(U,Q_n)\) is exactly the number whose first zero occurs at \(n\). Across all 71 primes, \(Q_n\) had 4,027 nonresidue hits, but only 2,429 were new. For the 34 primes above \(10{,}000\), the endpoint removed 1,538 of 153,589 remaining nonresidues. The forced hits are real, but this congruence class looks unpromising as a route to a counterexample; the evidence favors the conjecture without proving it.
