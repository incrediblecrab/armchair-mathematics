REPORT:

**No counterexample exists in this family.** The binary quadratic-residue parity double is distance-regular only for \(p=7\) and \(p=23\). The maximum in (2) is unique in both cases: it occurs at \(d\) for \(p=7\) and at \(d-1\) for \(p=23\).

| \(p\) | \(d\) | \(\theta_1\) | Exact scores \(i^2(1-u_1)/(1-u_i)\), in increasing order of \(i>d/2\) | Winner |
|---:|---:|---:|---|---:|
| 7 | 3 | 1 | \(3,\ 27/7\) | \(i=3\) |
| 23 | 7 | 9 | \(77/8,\ 1925/141,\ 63/4,\ 343/23\) | \(i=6\) |

For reproducibility, the cyclic generators of \(B\) were `0xb` and `0xae3`, respectively, with bit \(j\) denoting the coefficient of \(x^j\). The vertices are residues modulo \((1+x)g(x)\), joined by adding \(x^j\) for \(0\le j<p\). Exact breadth-first search verified constant neighbor counts in every layer about zero; translation gives the same check about every vertex. The scores above follow from recurrence (7).

**Why the exclusion holds for every prime \(p\equiv7\pmod8\).** Let \(w\) be the minimum weight of \(B\). The extended QR code is even and coordinate-transitive, so a minimum word can be moved to meet the punctured coordinate. Puncturing therefore lowers its minimum weight by exactly one, making \(w\) odd. Since \(C=B^\perp\) is the even subcode of \(B\), the coset \(\mathbf1+C\) consists of all odd words of \(B\) and lies at distance \(w\). The \(\theta_1=p-2w\) characters are indexed by weight-\(w\) words, and every one takes value \(-1\) on this coset. Thus, if the graph is distance-regular, \(u_w(\theta_1)=-1\). Strict cosine decrease forces \(d=w\): no later cosine can be below \(-1\).

Consequently \(B\) has exactly \(w+1\) distinct weights, one per distinct eigenvalue. Write \(w=2e+1\). Complementation pairs the even and odd weights, so \(C\) has exactly \(e+1\) weights including zero. The coset graph modulo **\(B\)** therefore has \(e+1\) eigenvalues and diameter at most \(e\). This says the radius-\(e\) balls around \(B\) cover the ambient space; minimum distance \(2e+1\) makes them disjoint. Hence \(B\) must be perfect.

The classification of binary linear perfect codes leaves only Hamming or Golay at dimension \((p+1)/2\). The Hamming parameters require \(p=2^r-1\) and \(r=(p-1)/2\), giving only \(p=7\); Golay gives \(p=23\). Independently, the exact sphere-volume scan found only \((p,e)=(7,1),(23,3)\) among all 308 eligible primes through 10,000. The classification, not the scan cutoff, rules out every larger prime. The endpoint conjecture remains open for other families.
