REPORT:

**No counterexample in the prescribed scan.** Of the 31 four-part Schur targets tested, 14 had identically zero coefficient and 17 had strictly positive integer coefficients at every degree between their endpoints.

| \(h=-k\) | \(\mu\) | Targets tested | Zero | Nonzero | Negative coefficients |
|---:|---|---:|---:|---:|---:|
| 2 | \((7,4,1)\) | 12 | 6 | 6 | 0 |
| 3 | \((9,5,1)\) | 19 | 8 | 11 | 0 |

For \(F=q^{h\sum_i i\mu_i}J_\mu(x;q,q^{-h})/(q-1)^{|\mu|}\), the two starting targets gave the exact factorizations
\[
\begin{aligned}
h=2:\quad [s_{(5,4,2,1)}]F
 &=q^{17}(1+q)^7(1+q^2)(1+q+q^2)^4,\\
h=3:\quad [s_{(7,5,2,1)}]F
 &=q^{32}(1+q)^9(1+q^2)^4(1+q+q^2)^6(1+q+q^2+q^3+q^4).
\end{aligned}
\]
Within each scan, the nonzero targets were **exactly those dominated by the starting target** \((2h+1,h+2,2,1)\). Thus the simultaneous resonance produced a boundary between zero and positive coefficients, not a sign change.

The computation used the four-variable triangular Macdonald operator with leading coefficient (1.1), then extracted \([x^{\lambda+(3,2,1,0)}]\Delta J_\mu\). Integer interpolation recovered the generic Schur coefficient before specialization: (2.5) gives degree bounds \((\deg_q,\deg_t)\le(27,18)\) and \((46,22)\), respectively. Substitution \(t=q^{-h}\) and division by \((q-1)^{|\mu|}\) were exact. This rules out the proposed counterexample in both specified windows; it does not settle Wilson’s conjecture.
