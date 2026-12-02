REPORT:

No counterexample: for **all 162 primes \(13<p\le 997\)**, the full sum \(S_p=\Phi_{35p}+\Phi_{39p}\) is primitive and irreducible in \(\mathbb Q[x]\). Its cyclotomic part is \(1\) in every case. This rules out the proposed counterexamples throughout the tested range, not for arbitrary \(p\).

**\(p=23\), indices \((805,897)\), degree \(528\).** Modulo \(17\), the squarefree factor degrees were \(2,2,15,15,40,73,73,77,77,154\). A rational split would give a proper monic integral factor \(U\). Since \(S_{23}\) has no real roots, \(U\) has even degree and is positive on \(\mathbb R\). Thus \(U(0),U(1),U(-1)\) must each be \(1\) or \(2\), since \(S_{23}\) equals \(2\) at all three points. Of the 510 proper nonempty even-degree subsets, **142, then 12, then 0** passed these tests modulo \(17\). No resultant test was needed.

**\(p=251\), indices \((8785,9789)\), degree \(6000\).** Write \(S_{251}(x)=x^{3000}H(x+x^{-1})\). The squarefree factor degrees of \(H\bmod 17\) were \(3,4,15,38,81,89,235,245,2290\). For each subset product \(G\) of the monic factors, form \(U(x)=x^{\deg G}G(x+x^{-1})\). Of 510 proper nonempty subsets, **85** passed at \(x=1\), **10** also passed at \(x=-1\), and **1** also passed the \(\Phi_5\) resultant test. That last subset had degrees \(15,38,89,235,245\) and gave
\[
\bigl(U(1),U(-1),\operatorname{Res}(\Phi_5,U),\operatorname{Res}(\Phi_{10},U)\bigr)
\equiv (2,2,1,15)\pmod {17}.
\]
The final residue **15** excludes it: \(S_{251}(\zeta_{10})=2\), and \(2\) is inert in \(\mathbb Q(\zeta_{10})\), so an integral divisor has positive norm either \(1\) or \(2^4=16\). Thus \(H\) is irreducible. The only remaining way \(S_{251}\) could split is as a pair of reciprocal primitive factors, which would make \(\lvert S_{251}(1)\rvert\) a square; it is \(2\).

The same subset sieve, intersecting surviving degrees across reduction primes when necessary, excluded every remaining case. At the endpoint \(p=997\), the trace factor degrees modulo \(47\) were \(1,2,52,65,112,311,4544,6865\); the \(x=1,-1\) tests alone reduced **254 subsets to 8 to 0**.
