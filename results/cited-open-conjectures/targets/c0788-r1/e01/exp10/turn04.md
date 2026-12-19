REPORT:

**The paired-column hypothesis is ruled out for every even \(m\ge2\).** At \(n=8\), two cores avoid an \(n\)-point zero sum, but neither survives adding the singleton. For every larger \(n=4m\) in the family, the core already contains an \(n\)-point zero sum.

| \(n\) | Distinct normalized cores | Cores without an \(n\)-point zero sum | Successful singleton extensions |
|---:|---:|---:|---:|
| 8 | 4,096 | 2 | 0 |
| 16 | 262,144 | 0 | 0 |

These searches used the exact \((q_i,r_i,t_i)\) interval test, with each \(a_i,s_i\) reduced modulo \(2m\), since adding \(2m\) only swaps paired heights. At \(n=8\), the two surviving cores have \(s_i=0\) and \(a_i=\pm i\bmod 4\), with one sign throughout. Direct enumeration gave respectively **\((196,490,28)\)** and **\((28,490,196)\)** seven-point subsets summing to \((0,-c)\) for \(c=1,2,3\).

For all larger cases, write \(m=2h\), \(h\ge3\). Take a full block \(L\) and two other, distinct blocks \(I,J\) with profiles
\[
(q_I,r_I,t_I)=(h+f,h-f,mu),\qquad (q_J,r_J,t_J)=(h,h,mv),
\]
where \(f\in\{0,1\}\), \(u\in\{h-1,h\}\), and \(h-2\le v\le h+1\). This selects exactly \(4m=n\) points. The permitted interval for \(t_I\) contains the proposed range with endpoint slack \(h(h-1)-f^2\); for \(t_J\) the slack is \(h(h-3)\).

Both coordinate sums are multiples of \(m\). After division by \(m\), the exact tests modulo \(4\) are
\[
\begin{aligned}
m(2L+I+J)+(m-1)+u+v&\equiv0,\\
2a_L+(m-1)s_L+a_I+us_I+a_J+vs_J+2f&\equiv0.
\end{aligned}
\]
The tests depend only on \(h\bmod4\) and the six free parameters modulo \(4\). For **each** of the four classes of \(h\), 96 templates passed the horizontal test; every one of the \(4^6=4096\) parameter classes passed the vertical test on **16 to 48** of those templates. Thus no singleton choice can produce a counterexample in this family. This supports, but does not prove, the unrestricted conjecture.
