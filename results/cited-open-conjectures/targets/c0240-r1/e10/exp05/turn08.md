REPORT:

No counterexample. For all 421 specified targets—190 at \(n=29\) and 231 at \(n=31\)—the **unrestricted maximum is exactly 1,024 families’ members**, giving densities \(2^{-19}\) and \(2^{-21}\), respectively. Taking all subsets of one translate of \(D\) as omissions attains the bound.

For the proposed rank-four parity space at \(n=29\), 153 targets had only the zero good label. The other 37 had 67, 68, 116, or 129 good labels, but in every case the quotient graph’s root coloring ruled out 65 mutually compatible labels without branching. No 1,040-word candidate survived. At \(n=31\), binary upper certificates ruled out every target before clique search.

**Exact upper certificate.** Assign ten-bit columns \(c_i\) so the ten columns on every host \(D+t\) are independent. Distinct compatible omissions \(X,Y\) then have different column XORs: their nonempty symmetric difference lies in a host and cannot sum to zero. There are only 1,024 XOR values. Polynomial columns certified 125 targets at order 29 and all 231 at order 31; individually constructed columns certified the remaining 65. All **12,671** host ranks were checked. One compact example is \(n=31,(r,s)=(9,10)\): take \(c_i=x^i\bmod (x^{10}+x^6+x^5+x^4+1)\) over \(\mathbb F_2\). On \(D\), \(x^{10}\) supplies the missing \(x^4\) coefficient; \(x^{31}=1\) modulo the polynomial, so every cyclic shift is also a basis.

The whole-coset search gave two broader exclusions:

- **For this two-outlier template at every cyclic order, no positive-rank coset packing wins.** Compressing outside a pivot of a nonzero period makes that coordinate free, so every pair of omissions must fit in a host containing the pivot. After translating the pivot to zero, these hosts are \(D-b\), \(b\in D\). Preserving equal two-term sums gives a well-defined difference map that is injective on each such host. The parameter enumeration reduced all orders to 5,543 models of order at most 64; all 55,430 anchored host ranks were ten.
- **For arbitrary ten-point \(D\) at every cyclic order, no packing of rank six or higher wins.** Six free pivots would require 17 residual omissions in four-point hosts. All 10,380 incidence patterns needed for at most five hosts admitted binary upper certificates. With six or more shifts, Kneser’s bound left stabilizer orders \(2,3,6,7,8,9,10\); the first two reduced to explicit small configurations, and the remaining 83 models passed all 543 host-rank checks.

The hypothesis is therefore ruled out on its proposed targets, not merely unsuccessful in a bounded search. The general density conjecture remains unresolved.
