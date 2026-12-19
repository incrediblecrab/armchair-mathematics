REPORT:
**The proposed family is ruled out.** For every threshold \(T\) and every labeling of its 15 primes, the only square indices are \(0\) and \(54\). Thus \(Q(55;24DE,(4D-81E)^2)=2\), versus \(Q(55;24,1)=12\). Neither endpoint anchor filter ever passes.

The certificate covers all choices of the eight primes in \(D\), not just the 15 prescribed sign words. Let \(L_8\) be the product of the smallest eight primes and \(U_j\) the product of the largest \(j\). For windows with smallest prime greater than 3, the following inequalities suffice:
\[
162U_7<2L_8,\qquad 6U_8<8L_8-162U_7,\qquad 8U_8+162U_7<10L_8.
\]
They imply \(x>0\). For any two distinct square roots \(r<s\) in the progression, \(s-r\) is even and at most \(y-x=162E<2L_8\), so at most seven of the window primes divide it. Since \(q\mid(s-r)(s+r)\), a product \(M\) of eight window primes divides \(s+r\). But \(6U_8<s+r<10L_8\), so \((s+r)/M\) is an even integer strictly between 6 and 10: **every pair sums to a multiple of 8**. Three odd roots cannot satisfy that condition. The two endpoints are squares by \(y^2-x^2=54q\).

An exact sieve checked all **1,077,871** windows starting below \(2^{24}\). Only **305** failed the sufficient test. Across all \(305\binom{15}{8}=1,962,675\) exceptional progressions, quadratic-residue filtering followed by integer square roots found **zero interior squares**. Above \(2^{24}\), Dusart’s prime-interval bound gives a largest-to-smallest prime ratio at most \((541/540)^{14}<1027/1000\), which implies all three inequalities.

The endpoint span is therefore exact, but the proposed construction cannot produce even a third hit. This eliminates the hypothesis, not other progressions; the stronger conjecture remains unrefuted.
