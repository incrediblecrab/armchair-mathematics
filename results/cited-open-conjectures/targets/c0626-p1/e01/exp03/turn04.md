REPORT:

**No counterexample: the complementary-core construction fails for every odd \(r\ge3\) and dyadic \(q>2r-1\).** At \(r=3,q=8\), exhaustive indexed counting over all \(2{,}605{,}085\) projection assignments and spanning tag kernels gave minimum \(N_{24}=12{,}038{,}814\). Requiring every tag to be nonzero left \(672{,}280\) cases, with minimum \(22{,}380{,}120\).

The exact computations at \(r=3,5,7\) revealed the obstruction: an exceptional subset of size \(s\) and integer projection sum \(z\) fails to complete **exactly when** \(2z_i=s\) in every coordinate. This criterion rules out the whole family. Among the \(2r-1\) exceptional terms, at least \(r\) agree in their first projection bit. Their tags lie in dimension \(r-1\), so some nonempty subset has tag sum zero. Its first-coordinate sum is either \(0\) or \(s\), hence it is not balanced and completes to an \(rq\)-term zero sum.

Here is a proof of the computed criterion. Write \(a_i,c_i\) for the selected axis and complement counts, \(B=\sum c_i\), and \(L=rq-s\). Coordinate cancellation requires \(a_i-c_i\equiv-B-z_i\pmod q\). Summing forces
\[
(r-2)B\equiv s-\sum_i z_i\pmod q.
\]
Let \(b\) be its unique solution modulo \(q\), and choose centered representatives \(d_i\equiv-b-z_i\pmod q\). If all \(d_i=0\), then all \(z_i\) equal some \(z\) and \(2z\equiv s\pmod q\), hence \(2z=s\) since \(0\le z\le s<q\). Conversely, in this balanced case \(b\equiv-s/2\), and the bounds on the counts force \(a_i=c_i\). Then \(2B=rq-s\), contradicting \(B\equiv-s/2\pmod q\) because \(r\) is odd.

Otherwise some \(d_i\ne0\). Since \(L-\sum d_i\equiv2b\pmod q\), switch one nonzero \(d_i\) to its other representative of magnitude less than \(q\), if needed, to make the congruence hold modulo \(2q\). Now \(W=\sum|d_i|\le(r+1)q/2\le rq-2r\). With differences \(a_i-c_i=d_i\), adding pairs on each axis realizes every length of the correct parity from \(W\) to \(2r(q-1)-W\). This includes \(L\); the resulting \(B=(L-\sum d_i)/2\) is congruent to \(b\), so every coordinate cancels.

Thus \(N_{rq}>0\) throughout the proposed family. This eliminates the hypothesis, not the general conjecture.
