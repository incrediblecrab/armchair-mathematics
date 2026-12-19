REPORT:
No counterexample was found. The largest exact score was the quartic control \(3^4-5\cdot2^4=1\). It gives the integral point \((X,Y)=(45,300)\) for \((H,d)=(5,1)\), with \(M=80\) and \(P=30\). Thus \(R=M^2/P^3=32/135<1\); the larger-numerator score is also below one, at \(81^2/30^3=243/1000\).

| Family | Exhaustive bounded search | Convergents at maximal \(q\) | Best \(R\) | Best \(R\) with \(q\ge2\) |
|---|---|---:|---:|---:|
| \(s=3r,\ r\ge2\) | 38,498 signed pairs, \(p^r\le10^{10}\) | 384, including 23 with \(q\ge2\) | \(1/504\) | \(512/4640625\) |
| \(s=4m,\ m\ge1\) | 383 signed pairs, \(p^m\le250000\) | 33, including 6 with \(q\ge2\) | \(32/135\) | \(32/135\) |

The best Mordell case with \(q\ge2\) was \(3^6-11\cdot2^6=25\), with \(M=704\) and \(P=1650\). Neither family’s maximum increased when the convergent filter was removed. Thus smaller denominators cannot hide a win in either box: for fixed \(p,s,T\), \(P=|d|pT/q^{s-1}\) is smallest at maximal \(q\).

**All-height results:** Quadratic descent certified complete integral-point lists for 13,642 distinct Mordell equations covering 15,654 signed pairs, including 761 equations of provably positive rank. In the quartic family, 2-isogeny descent certified complete lists for 127 rank-zero equations, and a separate Pell-orbit computation certified 20 more of positive rank. A projection-only sieve ruled out eligible quartic points at every height for **346 of 383** signed pairs; the other 37 survived that sieve. Projection exclusions are not counted as complete curve lists.

The merged search was productive for certifying exclusions, but no all-height computation improved the bounded-search scores. The evidence favors the \(3/2\) bound in the tested families; it does not establish it for the unresolved curves or in general.
