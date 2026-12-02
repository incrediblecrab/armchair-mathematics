REPORT:

**No counterexample occurs among the 5,121,304 compatible selections of up to three blocks.** The minimum \(R=B^2/(4AC)\) is \(27097920/6743269\approx4.018514\), attained by a mixed rank-\((6,7,7)\) triple. Mixing block types improves slightly on the best single block (\(R\approx4.021454\)), but never approaches the counterexample threshold \(R<1\).

| Blocks | Compatible selections | Exact minimum \(R\) | Attaining block masks |
|---:|---:|---:|---|
| 0 | 1 | \(72029169/17871748\) | none |
| 1 | 377 | \(43362225/10782724\) | `0x71ff` |
| 2 | 56,802 | \(14919325/3712108\) | `0x7f15`, `0x7f2a` |
| 3 | 5,064,124 | \(27097920/6743269\) | `0x7f05`, `0x7f70`, `0x7f8a` |

Bits 0–7 encode the four consecutive Vámos pairs; bits 8–11 and 12–14 encode the two uniform lines. The minimizing blocks each contain both lines and have disjoint Vámos parts \(\{0,2\},\{4,5,6\},\{1,3,7\}\), so every pair intersects in rank exactly four. Compatibility was tested on labeled masks before grouping. Theorem 4.9 then gives additive changes to \((A,B,C)\), since a flag contains at most one coatom.

**Independent check of the minimum:** inverting the defining sign-twisted reversed characteristic kernel on the rebuilt lattice, with rank counts \((1,15,98,356,737,703,1)\), gave \(H^*\) coefficients \((845,27505,118191,118191,27505,845)\) in ascending order. These recover \((A,B,C)=(845,23280,39901)\) and discriminant \(407093020\); an exact Sturm count found five distinct negative roots.

Every selection had \(A,B,C>0\) and \(R>1\), so its two gamma roots are distinct and negative. Each lifts to a negative reciprocal pair of zeros of \(H^*\), with \(-1\) the fifth zero. This rules out the proposed family, not the general conjecture.
