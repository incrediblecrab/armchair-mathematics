REPORT:

Every 35-term sequence in \(C_4^5\) containing eight disjoint constant triples of affine parity rank four has \(N_{20}>0\). The exact search excluded all **98,304 normalized packet lifts** and every choice of eleven extras. This family cannot yield a counterexample; the unrestricted conjecture remains unresolved.

After normalizing five packet values to \(0,e_1,e_2,e_3,e_4\), the disjoint exclusion counts were:

| Dependency weights | Last three parity masks | Packet 20-sum | Packet 4-sum next | All histograms rejected | Lifts requiring pair test | Survivors |
|---|---|---:|---:|---:|---:|---:|
| \(4^7\) | \(3,5,6\) | 6,524 | 5,348 | 20,896 | 0 | 0 |
| \(4^6 8\) | \(3,5,9\) | 16,645 | 0 | 16,010 | 113 | 0 |
| \(4^5 6^2\) | \(3,5,10\) | 17,268 | 2,556 | 12,944 | 0 | 0 |

A 4-sum suffices because the remaining 31 indexed terms, lifted as \((g,1)\) to \(C_4^5\oplus C_{16}\), force a disjoint 16-sum: the Davenport constant is 31, and 16 is the only positive multiple of 16 available. This also handles repeated packet parities directly: two copies from each of two such triples sum to zero.

For distinct parities, the computation tracked exact subset-sum supports \(R_m\), updating by \(R'_m=R_m\cup(x+R_{m-1})\) for each indexed term. A quotient histogram was rejected whenever an attainable extra subset of length \(j\) and quotient sum \(a\) had its entire opposite coset in \(R_{20-j}\). Only type \(4^6 8\) survived this screen: **832 lift–histogram pairs**. Its three residual lift orbits had sizes \(1,64,48\), with respectively \(16,12,1\) surviving histograms per lift.

For each residual histogram, fixing one or two actual extras and repeating the coset test gave necessary pair compatibilities. A value had capacity one if its equal pair failed, and at most three otherwise. Iteratively deleting any value whose compatible closed neighborhood lacked the required capacity in some quotient class emptied **every** domain. Thus no residual histogram can supply eleven extras avoiding a 20-sum.
