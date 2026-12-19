REPORT:

**No counterexample exists for the tested mechanism.** For \(21\le n\le26\), no tree with a spectral-center edge splitting it into branches of orders 8–13 and **unequal** radii beats or ties the best balanced double comet. At every tested order, the unique best comet parameter was \(k=5\).

| \(n\) | Unequal-radius branch pairs with \(\Delta<U_n\) | Rooted joins also passing \(\alpha_H(a)\alpha_J(b)<U_n\) | Of those, actual spectral-center edges |
|---:|---:|---:|---:|
| 21 | 227 | 18 | 3 |
| 22 | 161 | 7 | 0 |
| 23 | 180 | 10 | 2 |
| 24 | 113 | 6 | 0 |
| 25 | 86 | 13 | 3 |
| 26 | 30 | 0 | 0 |

Both filters were checked with exact rational enclosures, using \(\alpha_H(a)^2=p_{H-a}(r_H)/p'_H(r_H)\). For each of the 54 surviving joins, I isolated the two largest roots of \(p_Hp_J-p_{H-a}p_{J-b}\) and compared their difference with the minimum over **all** same-order comet parameters. There were 49 strict losses and five ties. Each tie was the best comet itself, cut at a noncentral edge.

**Closest surviving spectral-center case, relative to its best comet:** start with \(C(5,10)\), label its hub-to-hub path \(v_0,\ldots,v_9\), and add one leaf at \(v_5\). The tested center edge is \(v_4v_5\). This order-21 tree has characteristic polynomial
\[
x^9(x^{12}-20x^{10}+150x^8-521x^6+838x^4-539x^2+80).
\]
Exact root isolation gives
\[
10^{12}g(T)\in[3786795000,3786795001],\qquad
10^{12}g(C(5,11))\in[1373336738,1373336739].
\]
Even this candidate’s gap is more than \(2.757\) times the best comet gap. The bounded unequal-radius mechanism is ruled out; equal-radius branches, other branch sizes, and other orders remain outside this test.
