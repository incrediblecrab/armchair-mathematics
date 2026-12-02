REPORT:

**No counterexample was found.** The seven-branch Fano construction cannot beat \(2^{-|B|}\) at any prime order, or when the offset differences generate a subgroup of order at most 18. The tested composite-order deformations also failed to beat the bound. This is evidence against the proposed construction, not a proof of the general conjecture.

| Exact search | Result |
|---|---|
| Every \(B\) and every offset tuple, repetitions allowed, for \(n\le18\) | No excess in 595,152,789 configurations after symmetry and common-witness reductions. This extends to offset subgroups of order at most 18: restricting to each subgroup coset gives a local Fano family, and the local bounds multiply. |
| Complements of at most three cyclic intervals, seven distinct translates, \(|B|,|D|\ge4\) | No excess at any composite order from 20 through 36. |
| Seven blocks of widths 1–4, every prefix length, offsets at block starts, \(|B|\ge4,\ |D|\ge3\) | Among 14,817,420 cases, 385 tied, including 113 with seven distinct translates. With distinct translates, no strict result reached even \(7/8\) of the target. |

**Seed certificate.** For \(n=7m\), \(D=\{0,-m,-3m\}\), and \(t_j=jm\), the branch for \(L_i\) allows exactly the complements \(\varnothing\) and \(\{im\}\). The 36 inclusion–exclusion terms are seven 2s, twenty-one 1s, seven 1s, and one 1. Thus \(N=14-21+21-6=8=2^{|D|}\), as independently computed for \(m=1,2,5\). This is a non-star tie, not a violation.

**Why prime orders are ruled out.** Enumerating all 877 equality patterns of the offsets gave either a common witness or minimal branch offset sets \(T\) satisfying \(\sum_T2^{-|T|}\le1\), with \(|T|\in\{2,3\}\). For prime \(n\), non-arithmetic-progression \(B\), and \(|D|\ge4\), Cauchy–Davenport and Vosper’s theorem give \(|B+T|\ge |B|+|T|\): equality at one less would force \(B\) to be an arithmetic progression. Summing the branch sizes \(2^{n-|B+T|}\) therefore gives at most \(2^{|D|}\). Arithmetic progressions reduce to intervals by dilation.

For \(|D|\le3\), the only remaining prime-order case is a non-progression triple \(D\). Each pair lies in at most one translate of \(D\). If a member’s complement contains a pair, every member’s complement must lie in that same translate, giving at most eight members. Otherwise the complements are empty or singletons; fixing one singleton, every other singleton differs from it by one of the at most six nonzero elements of \(D-D\). Again \(N\le8=2^{|D|}\).
