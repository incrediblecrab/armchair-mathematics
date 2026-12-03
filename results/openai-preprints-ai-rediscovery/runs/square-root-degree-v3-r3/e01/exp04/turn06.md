REPORT:

No Lean proof of `answer_P` or `answer_notP` was obtained. The exact computation **rules out every cubic Boolean gate** for the common-bias, single-gate fixed-point attack. It also rules out every degree-four gate whose diagonal acceptance polynomial has a nonzero quartic coefficient, including the proposed 13-bit candidate.

**Cubic exclusion.** Write \(Q(p)=\sum_s c_sp^s\) for the acceptance probability on independent Bernoulli inputs. The \(c_s\) are integers: each is the sum of the degree-\(s\) multilinear monomial coefficients of the \(0/1\) truth table. The number accepting on layer \(j\) is therefore \(b_j=\sum_s\binom{n-s}{j-s}c_s\).

It suffices to pad to 12 inputs for degree three and 32 for degree four. Indeed, each relevant input of a degree-\(d\) gate has influence at least \(2^{1-d}\): its nonzero discrete derivative has degree at most \(d-1\), and fixing the variables outside a highest-degree monomial leaves that monomial nonzero. Total influence is at most \(d\) by Parseval for the sign-valued gate. Thus there are at most \(d2^{d-1}\) relevant inputs.

Of the 384,982 prefixes \((b_0,b_1,b_2,b_3)\) on 12 inputs, 114 gave \(c_3\ne0\) and valid counts on all layers. Exact root isolation found only \(Q=7p-18p^2+12p^3\) and \(1-Q\) with an interior fixed point of squared slope greater than three, both at \(p=1/2\). Neither is realizable. Normalize to \(Q(0)=0\) and restrict to its seven accepting singletons by setting the other inputs to zero. The restricted diagonal must be
\[
7p+ap^2+(e-7-a)p^3,\qquad e\in\{0,1\}.
\]
Its layer-two count is \(42+a\le21\), so \(a\le-21\). Its layer-four count is then \(112+6a+4e\le-10\), a contradiction.

A drop in diagonal degree does not leave a cubic loophole. For equal endpoint values, conjugate by \(p\mapsto1-p\) to make both zero. A quadratic diagonal then has form \(Ap(1-p)\) with integer \(0\le A\le3\), since a nonconstant gate has \(Q(1/2)<1\). At an interior fixed point \(A>1\) and \(Q'=2-A\). For endpoints \(0,1\), an interior fixed point forces the quadratic to be the identity. For endpoints \(1,0\), write \(Q=1-p+Ap(1-p)\); the endpoint slopes force \(|A|\le1\), and at a fixed point \(r\), \(|Q'(r)|=1+A^2r(1-r)\le5/4\).

**Quartic exclusion.** On 32 inputs, normalizing by output complementation and simultaneous input reversal left 1,408 layer-feasible profiles with \(c_4\ne0\). Of these, 265 had exact fixed-point gain for \(Q\) or \(1-Q\). Only 55 also passed integer Parseval: if \(w_j=[t^j]16Q((1-t)/2)\), then
\[
\sum_{j=1}^4|w_j|\le w_0(16-w_0).
\]
Indeed, \(w_j\) is the sum of the integers \(16\widehat g(S)\) on level \(j\) for the \(0/1\) gate \(g\); each integer's absolute value is at most its square. This also gives the enumeration bound \(|c_4|=|w_4|\le64\).

**All 55 failed by exact rational certificates.** Partition the inputs into the \(a=c_1\) accepting singletons and the other \(b=32-a\) inputs. If \(z_{st}\) is the aggregate monomial coefficient using \(s,t\) inputs from the two classes, then \(\sum_{s+t=k}z_{st}=c_k\). The acceptance fraction on cell \((i,j)\) must satisfy
\[
0\le U_{ij}=\sum_{s,t}z_{st}
 \frac{\binom{i}{s}\binom{j}{t}}{\binom{a}{s}\binom{b}{t}}\le1,
\]
summing over possible class sizes. For each profile or its reversal, a nonnegative integer combination of these inequalities cancelled every free coefficient and gave a strictly negative upper bound on zero. Floating-point LP selected supports only; cancellation and negativity were checked in exact arithmetic.

For the proposed \(Q=7p-17p^2+10p^3+p^4\), the gain itself is genuine: at \(r=(\sqrt{145}-11)/2\), \(Q(r)=r\) and \(Q'(r)=72\sqrt{145}-869<-2\). But on its proposed \(7+6\) inputs, writing \(D_{ij}=1-U_{ij}\), the profile equalities give
\[
\begin{aligned}
&29400D_{1,3}+203D_{1,6}+33831D_{2,0}+48384D_{2,1}
 +21420D_{2,2}+63D_{6,0}+1470D_{6,1}+68D_{7,0}\\
&\qquad {}+9450U_{4,5}+3645U_{7,4}=-11592 .
\end{aligned}
\]
Every term on the left would be nonnegative for a truth table.

These are gate exclusions, not a bound for general Boolean functions. In particular, the quartic enumeration skipped \(c_4=0\): a gate of actual degree four can have a cubic diagonal without being a cubic gate. That case, higher degrees, and compositions not governed by one common-bias fixed point remain unresolved.
