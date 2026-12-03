REPORT:

**No interior common-bias cycle of Boolean gates of degree at most three beats the square-root degree threshold, even using absolute coordinate gains and allowing arbitrary cycle length.** This is an exact computational exclusion, not a Lean proof of `answer_P` or `answer_notP`. Neither is settled.

For a gate \(f\), let \(F\) be its multilinear extension, \(G(m)=F(m,\ldots,m)\), and \(A(m)=\sum_i|\partial_iF(m,\ldots,m)|\). The key result is the one-step bound, for \(d=\deg(f)\in\{2,3\}\) and \(-1<m<1\),
\[
\frac{A(m)^4}{d^2}
\left(\frac{1-m^2}{1-G(m)^2}\right)^3
\le \frac45.
\]
A nonconstant gate has \(|G(m)|<1\) at interior bias because the product measure has full support. A degree-one Boolean gate is a signed dictator, for which \(A=1\) and \(G(m)^2=m^2\). Thus on a cycle \(m_{j+1}=G_j(m_j)\), the variance factors cancel **exactly**, giving
\[
\prod_j A_j(m_j)
\le (4/5)^{s/4}\sqrt{\prod_j d_j},
\qquad s=\#\{j:d_j\ge2\}.
\]
In particular, approximating an interior cycle bias more accurately cannot supply the missing strict gain.

**Direct pair searches.** The following are rational enclosures; the first row measures **squared** gain, and the others measure gain.

| Inner and outer gates | Interior cases | Maximum enclosure | Threshold |
|---|---:|---:|---:|
| Oriented `0xe0ecea7f01a8c8f8`, then plus-AND | 6 profile-roots | \([3.609864,3.609865]\) | 6 |
| Five-relevant-input cubic, then oriented majority₃ | 7,660 profile-roots | \([2.391546,2.391547]\) | 3 |
| Two five-relevant-input cubics, isolated roots | 2,294,220 profile-roots | \([2.618033,2.618034]\) | 3 |
| Same, identity compositions of mean responses | 1,352 ordered profile pairs | \([2.236832,2.267608]\) | 3 |

The five-input enumeration glued two four-input truth tables: both quartic coefficients must vanish, and their four cubic coefficients must agree. These conditions are necessary and sufficient for the glued table to have degree at most three. Filtering for exact degree three and five relevant inputs gave 746,048 tables, 1,536 mean/absolute-partial profiles, and 90 means. For each ordered mean pair I isolated the roots of \(H(G(m))-m\) and enclosed the product of absolute gains by rational interval arithmetic. The two identically zero equations were checked on a partition of the entire bias interval instead. As a check on the largest isolated result, the response \(4G=-1+5m+5m^2-5m^3\) paired with itself attains gain product \((3+\sqrt5)/2\) at \(m=1/\sqrt5\).

**Why the one-step computation covers every cubic.** A relevant coordinate derivative of a degree-\(d\) Boolean gate is nonzero with probability at least \(2^{-(d-1)}\): fix the variables outside a highest-degree monomial of the derivative, and its coefficient survives, so at least one assignment on the monomial is nonzero. The derivative takes values in \(\{-1,0,1\}\), and Parseval gives total influence \(\sum_S |S|\widehat f(S)^2\le d\). Thus a cubic has at most 12 relevant inputs, and a quadratic at most four. Also \(4\widehat f(S)\) is integral for \(d\le3\): write \(f=1-2p\) in zero-one bits, where the coefficients of \(p\) are integer finite differences, then substitute each bit by \((1-x_i)/2\).

Pad a cubic to 12 inputs. Partition the coordinates by the sign of their partial at the bias under test, and put
\[
Q(x,y)=4F(x,\ldots,x,y,\ldots,y),\quad
g(m)=Q(m,m),\quad h(m)=(Q_x-Q_y)(m,m).
\]
Then \(g=4G\) and \(|h|=4A\). Swapping the groups or negating the output preserves the tested quantity, so the first group can have size \(6,\ldots,12\) and \(Q(1,1)=4\).

I enumerated a **superset** of these bivariate cubics as follows:

1. Enumerate the four corner values and the four edge polynomials. On an edge of dimension \(n\), the constant coefficient lies in \([-4,4]\), the linear coefficient has magnitude at most \(4\sqrt n\) by Parseval, and the two endpoint values determine the remaining two coefficients. The edges determine \(Q\): after subtracting the bilinear corner interpolant, it has the form \((x^2-1)(a+bx+cy)+(y^2-1)(e+ux+vy)\), whose six coefficients are recovered from the edges.
2. Apply necessary Parseval and layer tests on the edges and on \(Q\). A coefficient \(z\) aggregated over \(t\) masks costs at least \(tq^2+(2q+1)r\) in squared integer coefficients, where \(|z|=tq+r\), \(0\le r<t\); an empty orbit must have \(z=0\). The total budget is 16. On each Hamming layer of size \(N\), the sum of gate values scaled by four must lie in \([-4N,4N]\) and equal \(4N\bmod 8\). These sums follow by counting intersections of a mask with a layer point, separately in each group. This left 39,351 rows, giving 1,885 distinct \((g,h)\) pairs. No realizability assumption about the surviving rows is needed for an upper bound.
3. Put \(r=(16-g^2)/(1-m^2)\), an integer polynomial since \(g(\pm1)^2=16\). The normalized fourth power to bound is \(16h^4/(d^2r^3)\). After reflection and sign deduplication there were 537 nonconstant cubic-relaxation curves. For a rational upper bound \(K\), I tested \(Kd^2r^3-16h^4\) on both halves of \([-1,1]\). For power coefficients \(c_i\) on \([0,1]\), the degree-12 Bernstein controls are \(\sum_{i\le k}c_i\binom{k}{i}/\binom{12}{i}\). Nonnegative controls certify nonnegativity; midpoint subdivision handled inconclusive controls. The certificates used integer arithmetic after clearing denominators.

The sharp normalized fourth power for **actual quadratics**, enumerated on four inputs, was \(64/81\), attained by the curve \(48m^4/(1+3m^2)^3\) at \(m^2=2/3\). For the **cubic relaxation**, the maximum was the unique root in \([0.79445918,0.79445921]\) of
\[
25949267578125y^2-59125165920000y+30594251620352=0.
\]
Only one curve survived certification at the lower endpoint: \(r=16-20m^2+100m^4,\ h=-4+28m^2\). I do not claim that a cubic gate realizes this relaxation optimum. Its certified upper endpoint is already below \(4/5\).

This rules out the proposed counterexample mechanism for all degree-at-most-three gates on a common-bias cycle. It does not bound higher-degree gates, unequal input biases, or weighted coordinate gains, and so does not imply the formal proposition.
