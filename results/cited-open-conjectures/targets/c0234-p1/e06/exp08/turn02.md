REPORT:
**The tripling hypothesis succeeds: \(g(D(61,49))=g(D(62,49))=66\).** Replaying the same 66 increments from the zero edge using equation (1) returned both endpoints to zero in each dimension. In each replay, all 66 cyclic adjacencies held, all 66 part-labelled vertices were distinct, and there were no backtracks, including at the join. The paper’s lower bound is \(61+5=62+4=66\), so these cycles certify equality, not a counterexample.

**Reproducible certificate.** Work in \(\mathbb F_7[t]/(t^2+4t+1)\), encoding \(a+bt\) as the integer \(a+7b\) for \(0\le a,b<7\). The computed Möbius composition was \((2b+3)/(4b+4)\). Starting at \(t\), the orbit had codes `7,29,26,27,17,42,14,40,22,36,23` and returned to `7`. Every orbit entry lay outside \(\mathbb F_7\). The effective weights recovered the seed exactly; the seed and tripled transfer traces were \(X^{11}\) and \(X^{33}\), respectively. The shear product gave \(h=t\) and \(B+tC=(6+6t)X^{33}\).

The first 33 increments \(w\), in the same encoding, were:
```text
1,23,10,32,40,12,13,20,17,31,8,17,31,46,11,42,40,13,12,10,36,40,48,15,21,20,15,21,40,1,1,10,7
```
Append \(w_i/t\) for odd \(i\) and \(tw_i\) for even \(i\), in order with \(i=1,\ldots,33\). Starting at \([0]\langle0\rangle\), apply the resulting word alternately to \(l_0,r_0\), beginning with \(l_0\). Hold the opposite endpoint fixed and solve (1) in increasing coordinate order, setting \(l_1=l_2\) as soon as \(l_2\) is computed. This verifies the conjecture at the two tested parameters; it does not settle it generally.
