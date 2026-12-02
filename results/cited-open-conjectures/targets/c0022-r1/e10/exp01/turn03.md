REPORT:

**Diameter-12 bipartite antipodal double covers are excluded.** In the remaining range \(34\le k\le296\), exactly 128 formal arrays had distance 10 beat both endpoints. Every one required a nonintegral eigenvalue multiplicity. Distance 9 never beat both endpoints. This closes the proposed family, not the general conjecture.

I enumerated every nondecreasing \((c_2,c_3,c_4,c_5)\) with \(1\le c_2\le c_5\le k/2\), set \(c_6=k/2\), and completed by reflection. The exact counts, independently reproduced without the modular sieve, were:

| Even \(k\) | Integral layers | Cubic has integer root | \(9\) beats both | \(10\) beats both | Winners passing multiplicities |
|---|---:|---:|---:|---:|---:|
| \(2\)–\(32\) | 3,071 | 59 | 0 | 2 | 0 |
| \(34\)–\(296\) | 1,848,496 | 1,616 | 0 | 128 | 0 |

The integer-root filter is necessary: if the antisymmetric cubic \(f\) were irreducible, its three roots would have equal multiplicities for \(A^2\). Their mean would then be \(k\) by trace, whereas their sum is \(\sum_{j=1}^5(k-c_{j-1})c_j\ge5k-4>3k\) for \(k>2\). The \(k=2\) case was checked directly. For each survivor I took \(\theta_1=\sqrt{\max\operatorname{roots}(f)}\), compared the scores by exact radical signs, and checked multiplicities using \(m(\theta)=|X|/\sum_{j=0}^{12}k_j u_j(\theta)^2\).

**An instructive false positive:** take \(k=50\) and \((c_2,c_3,c_4,c_5)=(2,2,2,4)\). This is one of 15 of the 128 formal winners that passed *all* intersection-number checks. Its cubic is
\[
f(T)=(T-16)(T^2-516T+57600),\qquad \theta_1^2=258+6\sqrt{249}\in(352,353).
\]
Thus \(u_1>18/50\) and \(u_2=(\theta_1^2-50)/2450<303/2450\). Reflection gives \(D(10,11)=100u_1-121u_2-21>87/2450\) and \(D(10,12)=56-144u_2>0\). But the root \(T=16\) requires **\(m(4)=208167925/31\)**, so no graph realizes this array.

Together with the supplied bounds excluding \(i\le8\) and excluding \(i=9,10\) for \(k\ge298\), no realization target remains in this family.
