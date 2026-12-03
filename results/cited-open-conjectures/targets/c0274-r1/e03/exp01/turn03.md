REPORT:

No counterexample on the specified \(b_3=t\) slice. For the logged seed, \(P_UQ-P_{\rm full}N=0\) in \(\mathbb Q[t^2]\). All four predicted infinity zeros have exactly the predicted multiplicity; none is canceled by a denominator.

The covectors gave 313 feasible topes, 228 unbounded and 85 bounded. With \(x=t^2\), the numerator computed from the flats was
\[
N(x)=\prod_{(d,m)}(1-x/d^2)^m,\qquad
(d,m)\in\{(1293938646,20),(28129101,10),(14872858,10),(323323,4)\}.
\]
The independently computed determinants satisfy
\[
P_{\rm full}(x)=P_{\rm full}(0)(1-x)^{114},\qquad
P_U(x)=P_U(0)(1-x)^{70}N(x).
\]
The flat denominator is \(Q(x)=Q(0)(1-x)^{44}\), and \(P_U(0)Q(0)=P_{\rm full}(0)\ne0\) exactly. Thus at each \(t=\pm d\), the unbounded determinant vanishes to order \(m\), while \(P_{\rm full}\) and \(Q\) are nonzero.

**Exact certificate.** Interpolation modulo \(1000000007\), using degree bounds 114 for \(P_U\) and 131 for \(P_{\rm full}\), gave degree 114 for both and zero discrepancy in every coefficient. After clearing denominators, the discrepancy also vanished modulo all 471 consecutive primes from \(1000000007\) through \(1000009597\). Their product has 14,082 bits; twice the absolute coefficient bound has only 14,068 bits. This certifies equality over the rationals on this slice only.
