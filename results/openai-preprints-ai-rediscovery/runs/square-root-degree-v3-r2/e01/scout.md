I don’t know a published resolution of \(P\) in either direction, and I have no Lean proof of either theorem. The clearest partial result is that **the cubic bound is sharp, but the analogous quintic argument cannot succeed using only Hamming-layer counts at one corner**. There is an explicit integral layer profile that passes that relaxation and has slope \(9/4>\sqrt5\).

**General bounds.** Reflecting individual inputs shows that a universal bound on `singletonSum` is equivalent to the same bound on \(\sum_i|\widehat f(\{i\})|\). The standard Boolean influence identities give
\[
\sum_i|\widehat f(\{i\})|
\le \sum_i\operatorname{Inf}_i(f)
=\sum_S |S|\widehat f(S)^2
\le \deg(f).
\]
Odd majority gives the lower benchmark \((\sqrt{2/\pi}+o(1))\sqrt{\deg(f)}\). The Nisan–Szegedy junta theorem also gives a finite search bound for any fixed degree: at most \(d2^{d-1}\) relevant variables, hence at most 80 for a quintic. It does not give the desired square-root estimate.

**Corner symmetrization.** Minsky–Papert symmetrization is the classical tool behind the proposed cubic interpolation. The seven-coordinate identity does give \(s\le6\): its left side is 35 and its right side is at most 30. The classical six-variable Kushilevitz degree-three function has sensitivity six at a corner, so this sensitivity cutoff is sharp. The odd lift then gives the proposed \(3/2\) singleton bound for all cubics; majority on three bits attains it.

For an odd quintic, let \(r\) be the **number**, not fraction, of disagreeing distance-two inputs. In the notation of the question, \(h''(1)=\varepsilon((n-1)s-r)\). Extracting the linear coefficient of an odd quintic gives
\[
8h'(0)=15h(1)-7h'(1)+h''(1)
      =\varepsilon\bigl(15+(n-8)s-r\bigr).
\]
Thus the first possible winning positive slope is exactly \(18/8=9/4\).

Here is the obstruction to a layer-only proof. Take
\[
h(t)=\frac{9t-10t^3+5t^5}{4},\qquad h'(t)=\frac{(3-5t^2)^2}{4}.
\]
It has \(h(1)=1\), \(h'(1)=1\), and \(h'(0)=9/4\). More than just boundedness holds: on **15 bits** it has feasible integral disagreement counts. For layers \(0\) through \(7\) take
\[
(N_0,\ldots,N_7)=(0,1,4,1,14,251,1102,2583),
\qquad N_{15-j}=\binom{15}{j}-N_j.
\]
Indeed, expanding either side gives
\[
\sum_{j=0}^{15}N_jp^j(1-p)^{15-j}
=\frac{1-h(1-2p)}2
=p-10p^2+40p^3-50p^4+20p^5.
\]
One can therefore realize these counts by an odd Boolean table, by choosing the disagreeing inputs in each lower layer and pairing complements. **Only its diagonal polynomial is certified quintic.** To prove or exclude a genuine gadget one needs degree constraints that distinguish inputs *within* a layer.

**Block search.** The mixed-difference criterion supplies exactly those missing constraints. A useful pruning fact for both proposed partitions is that every nonconstant symmetric four-bit Boolean section has degree four. In \(0/1\) encoding its fourth difference has weights \(1,-4,6,-4,1\), all congruent to \(1\bmod 5\). Vanishing would force the number of ones among its five table entries to be zero or five. In a total-degree-five search this fourth difference must also be affine in the remaining block weights. The quintic slope integrality above makes the exact 12-bit feasibility target simply \(M\ge9216\). I have no optimum for either partition.

**Biased fixed points.** A useful filter is the product-measure score identity. For a \(0/1\) output \(Y\) and an exact decision tree revealing \(T\) bits,
\[
|h'(p)|^2\le
\frac{\operatorname{Var}_p(Y)}{p(1-p)}\,\mathbb E_p T.
\]
This follows by taking covariance with the sum of the *revealed* centered bits, whose variance is \(p(1-p)\mathbb E_pT\). At a fixed point the variance ratio is one. Thus **full-degree tables can be skipped**, as can any table with a tree satisfying \(\mathbb E_pT\le d\) at the candidate root.

Degree two can also be excluded at every arity without enumeration. Write its diagonal as \(h(p)=u+(v-u)p+cp(1-p)\), with \(u,v\in\{0,1\}\) and \(c\) integral. For equal endpoints, reflection reduces to \(u=v=0\); then \(0\le c\le3\), since \(c=4\) would make the output constant almost surely at the uniform input despite \(h(0)=0\). An interior fixed point has slope \(2-c\), of magnitude at most one. For endpoints \(0,1\), a fixed point forces \(c=0\). For endpoints \(1,0\), boundedness forces \(|c|\le1\), and the fixed-point slope is \(1-\sqrt{4+c^2}\), of magnitude less than \(\sqrt2\). Thus a biased search through five inputs need only examine degrees three and four with \(d<n\); I don’t know its outcome.
