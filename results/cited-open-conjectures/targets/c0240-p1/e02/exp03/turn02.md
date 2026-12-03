REPORT:

**No counterexample: the multiplier-invariant search is exhausted.** The 120 choices of three cosets reduce to 12 representatives under nonzero scaling. I tested all 12 both with and without \(0\), using all 31 additive translates to compute each hole’s exact placement mask.

| \(d=|D|\) | Shapes tested | Largest total weight surviving the orbit filters | Largest compatible weight after filtering | Exact invariant maximum |
|---:|---:|---:|---:|---:|
| 9 | 12 | 273 | 116 | 512 |
| 10 | 12 | 435 | 176 | 1,024 |

Even **before** checking compatibility between orbits, the surviving weights were below the targets of 513 and 1,025 for every shape. Exact maximal-clique enumeration sharpened the bounds to 116 and 176. The former was attained for coset representatives \((1,2,11)\) and \((1,3,11)\) without \(0\); the latter for \((1,4,6)\) with \(0\).

The discarded singleton placements account for the difference between the filtered and full maxima. If \(P(H)=\{t\}\), invariance puts \(5H\) in the family with \(P(5H)=\{5t\}\). Compatibility forces \(t=5t\pmod{31}\), hence \(t=0\). Every hole must then lie in \(D\). Conversely, all \(2^d\) subsets of \(D\) form a compatible invariant family. Thus **the unshifted star is the unique invariant maximizer for every tested shape**. This rules out the proposed hypothesis, not counterexamples without multiplier symmetry.
