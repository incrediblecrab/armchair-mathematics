REPORT:

**No counterexample.** The recurrence gives an explicit 46-cycle in both \(D(41,137)\) and \(D(42,137)\). The paper’s lower bound is 46 in each case, so both girths are exactly 46.

**Certificate.** Starting at the zero edge, use the following half-word twice, incrementing \(l_0,r_0\) alternately, left first. After each increment, hold the opposite vertex fixed and solve (1) in increasing coordinate order, setting \(l_1=l_2\) as soon as \(l_2\) is known.
```text
2 99 72 42 113 48 118 126 26 119 110 85 85 110 119 26 126 118 48 113 42 72 99
```
At each \(k\), exact replay modulo 137 returned both endpoints to zero. All 46 cyclic adjacencies satisfied (1), including the closing edge; there were zero cyclic backtracks and 23 distinct vertices in each part. For \(P=\prod_{i=0}^{22}S(w_i)\), exact polynomial multiplication gave \(\operatorname{tr}P=2X^{23}\), \(\det P=-1\), and the full shear product \(P^2=I+2X^{23}P\).

**The construction works throughout the proposed family.** Let \(q\) be odd and \(n\ge3\) an odd divisor of \(q+1\). Choose \(\zeta\) of order \(n\). Frobenius sends \(\zeta\) to \(\zeta^{-1}\), so \(t=\zeta+\zeta^{-1}\in\mathbb F_q\). The recurrence \(w_0=2,\ w_1=t,\ w_{i+2}=tw_{i+1}-w_i\) gives \(w_i=\zeta^i+\zeta^{-i}\ne0\), since \(\zeta^{2i}\ne-1\).

In \(\operatorname{tr}\prod_{i=0}^{n-1}S(a\zeta^i+b\zeta^{-i})\), cyclic rotation forces every surviving monomial \(X^da^jb^{d-j}\) to satisfy \(n\mid 2j-d\). Only odd \(d\) occur: a trace term uses an even number of off-diagonal entries. Thus no \(d<n\) survives, and at \(d=n\) only \(a^n,b^n\) survive, each with coefficient 1. Setting \(a=b=1\) gives \(\operatorname{tr}P=2X^n\). Since \(\det P=-1\), the doubled word has shear product \(P^2=I+2X^nP\equiv I\pmod{X^n}\). This vanishes in every positive degree required by Theorem 3, certifying girth \(2n\) at \(k=2n-5,2n-4\) whenever \(k\ge2\). The general conjecture remains unresolved.
