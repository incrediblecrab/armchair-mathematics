REPORT:

**The rational two-gain ladder contains no counterexample.** For every \(t\in\mathbb Q\), the matroid has rank 9 and its dual Chow polynomial has **eight distinct, strictly negative zeros**. The family realizes 20 distinct labelled rank tables but only 13 distinct dual Chow polynomials. This exhausts the proposed family, not Conjecture 7.3.

**Exhaustiveness.** For each of the \(65{,}536\) edge subsets, I computed its spanning-forest rank plus the rank of its fundamental-cycle gain vectors. Each such vector has the form \((a,b+ct)\), so its coordinates and every two-by-two minor are affine in \(t\). The nonzero forms had exactly the 19 rational roots listed below. Each changed at least one subset rank; every other rational parameter has the rank table of \(t=5\).

**Exact results.** Write \(H^*(x)=(1+x)^8G(x/(1+x)^2)\). The last column gives the coefficients of \(G\) in ascending order, so it specifies \(H^*\) exactly. Counts are per parameter; grouped parameters have distinct labelled rank tables.

| \(t\) | Subsets losing rank vs. generic | Flats | Coefficients of \(G\) |
|---|---:|---:|---|
| Generic (\(t=5\) representative) | 0 | 17112 | 2171, 587164, 9311659, 20186798, 3596145 |
| \(-2\) | 90 | 16742 | 2130, 569332, 8959890, 19308364, 3422204 |
| \(-1\) | 1553 | 14542 | 1837, 468646, 7218185, 15329578, 2686527 |
| \(-2/3,-1/3,2/5,3/4,4/3,5/2,4\) | 4 | 17084 | 2168, 585703, 9278908, 20095844, 3576492 |
| \(-1/2\) | 100 | 16812 | 2138, 572784, 9019250, 19433939, 3442795 |
| \(0\) | 4150 | 12408 | 1495, 375892, 5731854, 12072970, 2100516 |
| \(1/4\) | 1 | 17104 | 2170, 586670, 9300043, 20152494, 3588209 |
| \(1/3\) | 89 | 16888 | 2146, 576673, 9105887, 19672497, 3493818 |
| \(1/2\) | 306 | 16231 | 2069, 544171, 8466152, 18072821, 3176233 |
| \(2/3,3/2\) | 5 | 17076 | 2167, 585209, 9267292, 20061540, 3568556 |
| \(1\) | 4116 | 12246 | 1450, 364694, 5578401, 11793836, 2060078 |
| \(2\) | 1242 | 15024 | 1890, 489313, 7591522, 16204297, 2851061 |
| \(3\) | 153 | 16832 | 2131, 571587, 9012380, 19448394, 3450832 |

**Computation from the definitions.** For comparable flats \(F\subseteq J\), put \(Z(y)_{FJ}=y^{\operatorname{rk}J-\operatorname{rk}F}\). The sign-twisted reverse characteristic kernel is \(K=Z(-x)^{-1}Z(-1)\). Since \(-\overline K=(xI-K)/(x-1)\), I obtained the polynomials by solving the top column of
\[
A H^*=Z(-x),\qquad A=\frac{xZ(-x)-Z(-1)}{x-1},
\]
on the actual flats of each rank table and reading the bottom entry.

**Root certificate.** Every row gives the same strict signs for \(G(-z)\):
\[
\begin{array}{c|ccccc}
z&0&1/128&1/8&1/2&+\infty\\ \hline
\operatorname{sign}G(-z)&+&-&+&-&+
\end{array}
\]
Thus each quartic has one root in each of four disjoint negative intervals. Each root \(u<0\) yields two distinct negative reciprocal roots of \(H^*\), since \(x/(1+x)^2=u\) is equivalent to \(x+x^{-1}=u^{-1}-2<-2\). Direct Sturm counts on \(H^*\) also gave \(V(-\infty)=8\) and \(V(0)=0\) in every case. Even the specialization \(t=0\), which changes 4,150 subset ranks, preserves the same separators.
