REPORT:
**The two-radius hypothesis is ruled out for every \(n>8192\).** Exact integer bisection tested all 1,055,026 admissible pairs with \(a\le128\). For 585,660 pairs the first equation was already strictly overshot at the least admissible \(m\); for the other 469,366 it was strictly overshot at the first crossing. There were no equalities. The largest crossing dimension was \(50{,}909{,}084\), at \((a,b)=(123,174)\).

An arithmetic obstruction removes the cutoff on \(a\). For both the layer indicator and the first difference of the jump profile, the normalized centered moments of orders zero and two are \(1-2R_a+2R_b\) and \(-2a^2R_a+2b^2R_b\). Deficit four requires both to vanish, hence
\[
R_b=\frac{a^2}{2(b-a)(b+a)}>\frac1{2b^2}.
\]
In particular, no prime greater than \(2b\) divides its reduced numerator or denominator.

If \(m\ge3b\), the \(2b\) consecutive integers from \(m-b+1\) through \(m+b\) are all greater than \(2b\). By the **Sylvester–Schur theorem**, their product has a prime divisor \(p>2b\). It divides exactly one term of that interval, so it cannot cancel in \(R_b=\prod_{i=0}^{b-1}(m-i)/(m+i+1)\). This contradicts the required value.

If \(m<3b\), then \(m\ge4096\) forces \(b\ge1366\). The last \(b/2\) factors of \(R_b\) are each less than \(5/7\), so \(R_b<(5/7)^{b/2}<1/(2b^2)\). The latter inequality was checked exactly at \(b=128\): \(2\cdot128^2\cdot5^{64}<7^{64}\). It persists at every even step because \(5(b+2)^2/(7b^2)\le5\cdot130^2/(7\cdot128^2)<1\).

Thus neither proposed profile can be a counterexample. Conjecture 1.1 remains undecided for profiles outside this family.
