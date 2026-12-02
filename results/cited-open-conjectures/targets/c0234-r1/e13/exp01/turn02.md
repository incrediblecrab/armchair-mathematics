REPORT:
**\(g(D(22,9))=26\).** An explicit 26-cycle attains the paper’s lower bound \(22+4\), so the proposed local factorization obstruction does not give a counterexample.

**Cycle certificate.** Encode \(a+b\omega\in\mathbb F_9\) by the digit \(a+3b\), with \(a,b\in\{0,1,2\}\) and \(\omega^2=-1\). Start at the all-zero edge and use these 26 increments in order:
```
1 3 4 7 7 3 7 4 8 5 1 3 3 6 2 7 4 8 2 8 5 5 8 6 2 1
```
Add each increment to coordinate 0 of the moving endpoint, alternating left then right. Hold the other endpoint fixed and solve (1) for coordinates \(2,\ldots,22\) in order, copying \(l_2\) to \(l_1\) immediately on a left move and keeping \(r_1=0\). After move 26 both endpoints were zero again. The 26 updated vertices were distinct with side labels, with **zero cyclic backtracks** and all **\(26\cdot21=546\) incidence residuals zero**, including on the closing edge.

**Exhaustive sieve.** Of the 472,392 monic degree-six \(B\) with \(B(0)\ne0\), **107,433** admitted roots, giving **376,462** distinct normalized CRT pairs \((B,d)\). Of these, **117,494** passed the full peel, and every one replayed successfully. Every pair reaching the eleventh cancellation finished all 26. Across degrees one through six, none of the 4,697 singular lift tests admitted a lift.

The displayed word came from the following coefficient vectors in ascending powers of \(s\): \(B=(5,0,0,0,0,0,1)\), \(d=(1,3,1,6,3,1)\), and \(E=(4,8,5,8,0,5,1)\), with \(BE=1+s(s^6-d)d\).
