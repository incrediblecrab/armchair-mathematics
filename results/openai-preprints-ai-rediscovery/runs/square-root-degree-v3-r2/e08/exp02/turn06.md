REPORT: Neither `answer_P` nor `answer_notP` was proved. Exact rational certificates exclude the proposed strict win \(\lambda^2>D\) for **every odd stationary ternary gate with at most five inputs and every positive cost ratio** \(r=c_2/c_1\). This excludes nonsymmetric gates as well. It is an exact computational result, not a compiled Lean theorem.

The certificates give the following bounds, uniform in \(r\):

| Cost bound \(D\) | Upper bound on \(\lvert\lambda\rvert\) |
|---|---:|
| \(1\le D<2\) | \(1\) |
| \(2\le D<3\) | \(37/28\) |
| \(3\le D<23/6\) | \(75/44\) |
| \(23/6\le D\) | \(125/64\) |

Each upper bound squared is at most the **left** endpoint of its interval. A stationary gate cannot have \(D<1\): its odd interpolant is nonzero and every odd monomial contains at least one first-power factor.

**Why the certificate covers every gate.** Pad to five inputs by ignoring unused coordinates. On inputs with \(p\) plus signs and \(m\) minus signs, let \(t_{pm}\) and \(v_{pm}\) be the permutation averages of \(T\) and \(T^2\), respectively. The distinction matters: \(v\) need not equal \(t^2\), but \(|t|\le v\le1\) since \(|T|=T^2\). By oddness it suffices to retain \(p\ge m\). The combined orbit has probability \(W_{pm}/1024\), where
\[
W_{pm}=(1+\mathbf1_{p\ne m})\binom5p\binom{5-p}m2^{5-p-m}.
\]
Thus stationarity gives \(\sum Wv=512\), and the objective is \(1024\lambda=\sum ot\), with \(o_{pm}=2W_{pm}(p-m)\).

A symmetrized monomial with \(i\) first powers and \(j\) squares contributes a multiple of the column
\[
\phi_{ij}(p,m)=[x^iy^j](1+x+y)^p(1-x+y)^m.
\]
Indeed, selecting \(x\) selects a signed first-power factor; selecting \(y\) selects a square. Unused coordinates contribute \(1\). For \(t\), only odd \(i\) with \(i+rj\le D\) occur. For \(v\), only even \(i\) with \(j+i/r\le D\) occur. Neither expansion needs a constant column because \(T(0)=0\).

Turn 4 supplied nine integer certificates \((\delta,u,A,B)\). For every allowed odd column the checker verifies \((A-\delta o)\cdot\phi_{ij}=0\); for every allowed even column it verifies \((B+uW)\cdot\phi_{ij}=0\). Consequently
\[
1024\delta\lambda
=A\cdot t+B\cdot v+512u
\le \sum_q\max(0,|A_q|+B_q)+512u.
\]
The inequality follows pointwise from \(|t_q|\le v_q\le1\). Applying it also to \(-T\) bounds \(|\lambda|\).

To cover continuous \(r,D\), the checker split \(r\) at \(1/2,1,3/2,2\), using the lower endpoint for \(r\) in the odd-column cost and the lower bound for \(1/r\) in the even-column cost. These replacements only **add** allowed columns. The relaxed costs are multiples of \(1/6\), so \(k=\min(24,\lfloor6D\rfloor)\) suffices, dropping all cost restrictions at \(k=24\). All \(5\cdot19=95\) cases were covered. The LP found the certificates; integer dot products and rational inequalities checked them.

**Exact gate optima.** Each entry below lists \(D:\max\lambda\) only where the maximum changes. The three-input enumeration found 115,488 stationary odd tables; the four-input bounds closed by SAT search.

| Inputs | \(r\) | Changes in the maximum |
|---:|---:|---|
| 3 | \(1\) | \(1:1,\ 3:3/2\) |
| 3 | \(3/2\) | \(1:1,\ 4:3/2\) |
| 3 | \(2\) | \(1:1,\ 5:3/2\) |
| 4 | \(1\) | \(1:1,\ 3:3/2,\ 4:55/32\) |
| 4 | \(3/2\) | \(1:1,\ 10/3:3/2,\ 4:27/16,\ 11/2:55/32\) |
| 4 | \(2\) | \(1:1,\ 3:3/2,\ 5:27/16,\ 7:55/32\) |

The unrestricted five-input maximum \(125/64\) is attained: output \(\operatorname{sgn}(Z)\) when \(|Z|\ge2\) or exactly one input is nonzero, and zero otherwise. In units of \(1/1024\), the positive-output mass is \(120+45+10+1+80=256\), and its \(Z\)-weighted mass is \(2(120)+3(45)+4(10)+5+80=500\). Oddness gives stationarity and \(\lambda=4(500)/1024\). Some **cost-constrained** five-input integer optima remain undetermined, but the certificates exclude a win at all of them.

The Lean attempt did not compile: unparenthesized two-term summands put the second term outside the binder, and `|*` failed to parse. No new Lean lemma is claimed. For the specified stationary law and monomial-cost test, a winning gate would need at least six inputs; the calculation does not exclude a sharper degree bound obtained from cancellations during iteration.
