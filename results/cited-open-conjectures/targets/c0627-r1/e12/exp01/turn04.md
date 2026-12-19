REPORT:

**No counterexample.** For every odd prime power \(q\ge5\), every \(0\le D\le q-5\), and every invertible upper frame \(U\), the sequence admits a \(4q\)-term zero sum using exactly \(2q\) terms from each layer. This rules out the entire opposite-layer family, not the general conjecture.

For the specified \(U=I+E_{23}+E_{31}\), one certificate works for **every** \(D\). In the support order from the question, take the lower and upper multiplicities
\[
(1,1,q-1,q-1,0)\ ;\ (0,q-1,q-1,2).
\]
Neither exceptional cell is used. The length is \(4q\), the integer coordinate sums are \((2q,q,2q,2q)\), and this profile alone contributes \((q-1)^2\binom{q-1}{2}\) indexed subsequences. At \(q=9,D=4\), summing the binomial weights of all feasible profiles gave **\(N_{36}=2{,}235{,}828{,}740{,}426{,}424\)**.

**Arbitrary frames.** Write \(m=D+4,\ u=q+3-m\), and let \(J_2\) count feasible upper triples in the \(2q+2q\) split, without indexed weights. Its exact minimum over all caps and frames is
\[
\min_{m,U}J_2=F(4)-h(q-1)-h(q),\qquad
F(u)=\binom{q+u}{3}-\binom{q-1}{3}-3\binom u3,
\]
with \(h(s)=3(\lfloor s/3\rfloor-\lfloor s/4\rfloor)-2\mathbf1_{3\mid s}\).

Indeed, invertibility gives \(F(u)\) distinct upper targets, so each lower hole costs at most one. For \(2m\ge q+2\), sorting the lower target and testing \(q<L_y(t)\le2q\) between successive coordinate wraps leaves precisely the permutations of \((a,a,c)\) with \(a\le c<2a\) and \(2m-q<2a+c\le q\). Thus there are at most \(q(q+3)/6\) holes, less than \(F(5)-F(4)\). At \(m=q-1\) only sums \(q-1,q\) remain as holes. The frame \(U=-2^{-1}I\) attains the bound: for every such hole \(y\), the upper basis counts \(2y\) need no modular wrap and the upper origin count is respectively \(2\) or \(0\).

For \(2m<q+2\), using \(t=0\) alone gives overlap at least \((q-1)(17q-27)/8\). Taking \(t=1\) adds the permutations of \((0,b,c)\) with \(b,c>0,\ 3\le b+c\le q\), and all triples of sum \(2q+1\) or \(2q+2\). These add \(3(\binom q2-1)+(q-3)^2\) distinct lower targets, putting the bound above \(F(4)\) throughout this range.

| \(q\) | Exact minimum \(J_2\), all frames and caps | Full feasible-triple count \(J\), specified \(U\), \(m=q-1\) |
|---:|---:|---:|
| 9 | 217 | 399 |
| 27 | 1,870 | 3,644 |
| 81 | 16,561 | 32,804 |
| 243 | 148,102 | 295,244 |

The worst central overlap grows as \(\tfrac52q^2+O(q)\), rather than approaching zero. At the last three boundary instances, enumeration across all length splits gave \(J=5q^2-1\): **every eligible upper triple except the zero triple worked**.
