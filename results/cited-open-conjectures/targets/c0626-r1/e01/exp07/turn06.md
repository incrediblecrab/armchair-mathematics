REPORT:

**No counterexample exists in the proposed Boolean-cube family at \(k=4\), for any \(q=3^a\ge9\).** At \(q=9\), all \(5{,}972{,}330{,}545{,}875\) multiplicity vectors of length \(68=4q+D(C_q^4)-1\) had \(N_{36}>0\).

The decisive computation was at the shorter length **58**. Of all \(7{,}974{,}757{,}067{,}895\) vectors \(M\in\{0,\ldots,8\}^{15}\) of that length, digit-split witnesses covered all but \(171{,}415{,}866\). Exact dynamic programming by subsequence length and coordinate sum modulo 9 found a 36-term zero sum in every remaining case. For example, ordering vertices by binary masks \(1,\ldots,15\), the vector \((5,2,2,8,8,7,6,5,8,0,6,1,0,0,0)\) has exactly \(1{,}381{,}802{,}922\) indexed 36-term zero sums.

This rules out larger exponents without extrapolation. Write \(q=9d\). For any proposed \(m\), the capacities \(\lfloor m_v/d\rfloor\) are at most 8 and have total at least
\[
\left\lceil\frac{72d-4-15(d-1)}d\right\rceil
=\left\lceil57+\frac{11}{d}\right\rceil\ge58.
\]
Trim them to total 58 and take a certified 36-term witness \(y\) modulo 9. Then \(dy\le m\) has length \(36d=4q\) and every coordinate sum is divisible by \(9d=q\). Thus \(N_{4q}>0\) throughout the family. This eliminates the hypothesis, not counterexamples outside it; the general conjecture remains undecided by this test.
