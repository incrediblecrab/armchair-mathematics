REPORT:

**No counterexample was found.** For every window size \(7\le k\le14\) and every \(n\ge15\), the exact maximum filling sum is the ear-star size \(C_{n-3}\). For \(k=15\), the same is certified for every \(n\ge64\); the finite range \(16\le n\le63\) remains unresolved. These results rule out the proposed construction in the certified ranges, not unrestricted intersecting families.

**Filling counts.** With \(m=n-k\) exterior vertices and \(t\) exposed chain edges, avoiding additional window chords is equivalent to avoiding ears at the \(t-1\) internal chain vertices. There are \(\binom{t-j}{j}\) ways to choose \(j\) nonconsecutive ear tips. Inclusion-exclusion gives the exact trace weight
\[
w(m,t)=\sum_{j=0}^{\lfloor t/2\rfloor}(-1)^j\binom{t-j}{j}C_{m+t-1-j}
=\frac{t+1}{2m+t-1}\binom{2m+t-1}{m-1}.
\]
The enumerated trace weights summed to \(C_{n-2}\), and those containing chord \((0,2)\) summed to \(C_{n-3}\), at the tested parameters.

**Why the finite result holds through \(k=14\).** Among the 742,899 nonempty 14-window traces, the exact maximum numbers of pairwise chord-intersecting traces with \(t\ge q\), for \(q=1,\ldots,12\), were respectively
\[
(208012,149226,90440,48450,23256,9996,3808,1260,350,77,12,1).
\]
The **same** star, all traces containing \((0,2)\), attains every entry. The upper bounds used bins of pairwise chord-disjoint traces: an intersecting family uses at most one trace per bin. Where a single packing did not suffice, the computation bounded the pool meeting a selected anchor before removing that anchor. Since \(w(m,t)\) is nondecreasing in \(t\), summing the tail bounds with coefficients \(w(m,q)-w(m,q-1)\), taking \(w(m,0)=0\), proves the finite result for every \(m\ge1\). Smaller windows are covered because enlarging the window preserves every shared witness chord.

**At \(k=15\), the limiting tie was not used as a finite certificate.** For families with no common window chord, the certified limiting upper bound was **65,964,728**, strictly below the ear objective **67,108,864**. Using the finite weights instead, the scaled ear-minus-upper-bound polynomial had all 13 coefficients positive when expanded in \(m-49\), certifying \(n\ge64\). Families with a common chord are already bounded by that chord’s star. At \(n=16\), the certified interval is still **[742,900, 788,320]**: only the lower endpoint is an exhibited family. The evidence favors the ear star; the upper endpoint is not a candidate counterexample.
