REPORT:

No counterexample. The even-half interpolation hypothesis works: it gives a sufficient field-size bound for every even half-length \(n=2m\). Below that bound, exact computation completed the cases \(n=10,14,16\). Thus the conjectured girth is attained for **every prime power \(q\ge4\)** in these three rows:

| Half-length \(n\) | \(k\) | Exact girth | Pole-degree bound \(\Delta\) | Large-field argument applies for |
|---:|---|---:|---:|---:|
| 10 | 15, 16 | 20 | 258 | \(q\ge424\) |
| 14 | 23, 24 | 28 | 698 | \(q\ge1097\) |
| 16 | 27, 28 | 32 | 1038 | \(q\ge1599\) |

**Exact certificate for the hardest \(n=10\) case.** Over \(\mathbb F_4=\mathbb F_2[\alpha]/(\alpha^2+\alpha+1)\), encode \(a+b\alpha\) as \(a+2b\). In ascending coefficient order, take
\[
 b=[1,0,1,1,1],\qquad D=[1,2,2,1,2],\qquad A=D+Y^5.
\]
Here \(b=(1+Y)(1+Y+Y^3)\): the four nodes comprise one rational point and one cubic Frobenius orbit. The peeled half-word is
\[
w=(3,1,2,1,3,2,1,3,2,1).
\]
Starting from the zero edge, use \(ww\) as alternating left/right color increments, left first. Solving (1) at each move returned **both endpoints to zero**, with all adjacency residuals zero and exactly **10 distinct vertices per part**, at both \(k=15\) and \(k=16\). This mixed orbit matters: an exhaustive census with \(A-D=Y^5,\ b(0)=1\) found **0 legal peels among 40 irreducible-quartic pairs**, but **4 among 40** squarefree pairs of orbit type \(1+3\), and **6 among 60** of type \(2+2\). The single-orbit failure was not nonattainment.

**Why the bound works.** Reverse \(A,b\) in degrees \(m,m-1\), calling the reversals \(a,\beta\). Take the first \(d\) rows of \(\beta,a,z\beta,za,\ldots\) in coefficient columns \(0,\ldots,d-1\). Eliminating the first column subtracts the leading-coefficient multiple used by the peel; deleting that column divides the remainder by \(z\). Iteration gives the pivot criterion: the minors for \(1\le d\le2m-1\) must all be nonzero, with the last denominator supplied by \(A(0)=1\). Exact tests on 1,000 pairs in characteristics \(2,3,5,11\) gave 227 accepts and 773 rejects, with no disagreement between minors and peeling.

On the branch \(t_i=sx_i,\ u_i\to0\), the scaled pair tends to \((Z^m,\prod_i(1-x_iZ))\). Expanding the limiting minor along the monomial rows leaves, up to sign, \(\det(e_{L+i-j})\), where \(L=m-1-\lfloor d/2\rfloor\). Setting the first \(L\) variables to one and the rest to zero makes this triangular with unit diagonal. Thus no characteristic kills the generic minor. All 143 such integer specializations for \(2\le m\le12\) had absolute determinant one.

Write \(H=\prod_i t_i\prod_{i<j}(t_i-t_j)\), and let \(H_i,b_i\) omit node \(i\). Interpolation gives the denominator-free identity
\[
 HD=Hb+Y\sum_{i=1}^{m-1}(-1)^{i-1}u_iH_i b_i.
\]
In each point variable, \(t\) has pole degree two and the pole divisor of \(u\) is bounded by \(m(t)_\infty\). Thus coefficients of \(b\) and \(HA\) have pole divisors bounded by \((t)_\infty\) and \(m(t)_\infty\), respectively. Across the minors there are \(m^2\) rows of the first kind and \(m(m-1)\) of the second. Including \(H\) itself gives exactly the predicted upper bound
\[
\Delta=2(m-1)+2m^2+2m\cdot m(m-1)=2m^3+2m-2.
\]
The normalization has genus at most \(m-1\): in odd characteristic one removes the square factor from \(1+4t^{2m}\); in characteristic two the Artin–Schreier right-hand side reduces to \(t^{\operatorname{oddpart}(m)}\). There are at most two points at infinity. Consequently, if \(q-1-2(m-1)\sqrt q>\Delta\), one can specialize the point variables successively without killing the product. Nonzero \(H\) ensures distinct nonzero nodes. The resulting legal half has \(A-D=X^{2m}\), so appending \(-w\) in **forward** order gives closure by the paper’s coefficient test.

**Finite-field trend.** Below the respective cutoffs, the first tuple of rational nodes sufficed for 78, 178, and 244 prime fields. The cases requiring nonsplit nodes in the search were \(q=4,5,7,8\) at \(n=10\); \(q=4,5,7,8,9,11\) at \(n=14\); and \(q=4,5,7,8,11,13,17\) at \(n=16\). A single orbit sufficed in every one except \((n,q)=(10,4)\). Powers of two and three below cutoff were checked directly; certificates over other prime fields persist in their extensions. Every successful search word was replayed under (1) at both indicated \(k\), with zero final residuals and \(n\) distinct vertices per part.

The hypothesis is **productive for proving attainment**, not promising as a source of counterexamples in these cases. The general conjecture remains open.
