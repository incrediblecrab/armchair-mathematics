REPORT:
**The shallow-failure hypothesis is ruled out.** For every \(61\le n\le144\) and every \(k\) from \(\lfloor2\sqrt n\rfloor-8\) through \(\lfloor2\sqrt n\rfloor+4\), all four iterates were strictly positive. That is 1,092 positive entries per order, with no zeros or negatives.

I reconstructed the cumulative counts from Gessel’s determinants through size 32, multiplying each coefficient by \((n!)^2\) before CRT reconstruction. The 32-prime product exceeded \(144!\), so the counts were uniquely determined; the size-two counts matched the Catalan formula for every \(n\). I differenced adjacent cumulative counts and applied \(L\) over the integers, retaining four extra coefficients on each side.

At every order, the smallest normalized margin \(L^r(P_n)_k/(L^{r-1}(P_n)_k)^2\) occurred at \((n,k)=(144,28)\). For orders 1–4, those minima multiplied by \(10^6\) and rounded down were respectively **114127, 209213, 370446, 601639**. Thus even at the weakest tested location, the normalized margin increased with iteration. This finite exclusion supports Conjecture 1.2 in the tested region but does not settle it.
