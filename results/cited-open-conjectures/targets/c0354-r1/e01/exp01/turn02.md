REPORT:
**No counterexample: the switch maximum is \(20{,}541{,}872=P\).** Of the \(3^8=6{,}561\) threshold tables on each side, 464 passed all trace-pair checks, including equal traces. Exactly six of the \(464^2=215{,}296\) feasible pairs attained \(P\), and all six describe products. Requiring both sides to use threshold 6 lowered the maximum to \(19{,}496{,}960\), a deficit of \(1{,}044{,}912\).

One maximizer, in core-mask order \(0,\ldots,7\), is \(a=(7,7,7,7,7,7,7,7)\), \(b=(6,6,7,7,7,7,8,8)\). Equivalently, require at least 7 ones on \(X\) and at least 8 zeros on \(Y\) together with the two core coordinates labeled by bits 2 and 4; the remaining core coordinate is free. The exact minima are \(2\cdot7-12=2\) common ones and \(2\cdot8-14=2\) common zeros. Its size is \(2T(12,7)T(14,8)=2\cdot1{,}586\cdot6{,}476=20{,}541{,}872\).

The independent product calculation attained \(P\) at first-block sizes \(12,13,14,15\). This rules out the proposed switch, not other \((2,2)\)-families on 27 coordinates.
