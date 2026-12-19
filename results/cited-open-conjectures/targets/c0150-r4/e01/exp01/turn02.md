REPORT:

**No counterexample exists at orders 18 or 19.** Every unlabelled tree at each order had a distinct pair of stable-specialization residues modulo \(998244353\).

| Vertices | Trees enumerated | Pairs tied at \(q=3\) | Pairs still tied at both \(q=3,9\) |
|---:|---:|---:|---:|
| 18 | 123,867 | 14 | 0 |
| 19 | 317,955 | 53 | 0 |

The enumeration used unordered rooted branches at a unique centroid, or an unordered pair of rooted halves for trees with two centroids. The residues evaluate the **stable rational function**, not a finite-color specialization: in the rooted recurrence, \(F_T(q^c)\) counts colorings with root color \(c\), and \(L(z^k)=(1-q^k)^{-1}\) sums over all \(c\ge0\). Every denominator was invertible at both evaluation points. Equal stable series would therefore have matched at both points, so zero surviving pairs is an exact exclusion.

Different orders cannot collide either: in edge inclusion–exclusion, the empty edge set contributes \((1-q)^{-n}\), while every nonempty edge set has fewer than \(n\) components and hence a lower pole order at \(q=1\). Together with the paper’s reported verification through order 17, this verifies Conjecture 2.11 **through order 19**, without settling it in general.
