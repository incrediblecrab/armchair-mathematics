REPORT:

**No counterexample.** On all 21 twin-free, non-3-colorable saturated ten-cell cores, including the 14 targeted by the hypothesis, exact certificates exclude every positive-weight stationary point with
\[
p=\frac{s^+}{n^2}\ge\frac7{16}=\frac49-\frac1{144}.
\]
The stationary-crossing hypothesis is therefore ruled out for these cores. This does not prove (3) for arbitrary graphs.

The coefficient Jacobian had full row rank at an explicit rational weight vector on every core. On 116 one-parameter families, the rank test eliminated 25 families outright; implicit differentiation of the sign factors eliminated all 387 isolated positive rank-drop candidates. One family was identically rank-deficient. The decisive test was not sampling: with \(S=\sqrt W A\sqrt W\), \(P_+\) its positive spectral projector, and \(Q=\sqrt W P_+\sqrt W\), full stationarity requires \((AQA)_{ii}=p\) at **every** positive cell. Lifting these equations with \(w_iw_j\) and \(w_iQ\) gave infeasibility certificates on all 21 full simplices at threshold \(7/16\). Floating-point optimization proposed the multipliers; integer arithmetic verified the contradictions.

**The maximum on each closed weight simplex is exactly \(4/9\), attained only on the boundary.** The proper-support check covered 21,462 labeled support occurrences. After coloring, twin, union, and join reductions, all 150 residual isomorphism classes were excluded as sources of a violating maximum. Equal mass on a triangle attains \(4/9\): its nonzero normalized eigenvalues are \(2/3,-1/3,-1/3\). Thus the \(1/144\) margin applies to interior **stationary points**, not to all positive weights.

The identically rank-deficient family also has a short independent certificate. Take graph6 `I@UmfZr~_`, with independent-cell sizes \(b=(184,8,8,184,184,184,184,13,13,x)\), \(x>0\). Its clique number is 3 and \(n=x+962\). Let \(Z\) have rows
```text
(-11,  0, 19,   0,  0)  (-11, 18,   6,  6, 18)
(-11,-18,  6,  -6, 18)  (-11, 18,   6, -2, -1)
(-11,-18,  6,   2, -1)  (-11, 11, -16,  3,  0)
(-11,-11,-16,  -3,  0)  ( 12,  4,  -6,-28, -6)
( 12, -4, -6,  28, -6)  ( 19,  0,   0,  0,  0)
```
Read the rows left to right. For \(T=24^2A+ZZ^\top\), the PSD Gram bound gives \(24^4s^+\le\sum_{ij}b_ib_jT_{ij}^2\). Direct expansion gives
\[
2\cdot24^4 n^2-5\sum_{ij}b_ib_jT_{ij}^2
=11947x^2+2469168x+1941353088>0.
\]
So even where the rank filter says nothing, this entire family satisfies \(s^+/n^2<2/5<4/9\).
