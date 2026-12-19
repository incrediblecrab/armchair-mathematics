REPORT:

**No counterexample.** For \(q=4,\ r=k=7\), the conjectured threshold is 49. Both proposed constructions force an indexed zero-sum 28-set at that length. For the zero-sum doubled seed, the exact forcing point is already **38 terms**: five even-height additions can avoid a zero 28-set, but six never can.

**Two graphs.** All 152 mark placements, modulo permutations of identical horizontal copies, gave inconsistent avoidance equations. The singleton was never needed. A compact certificate uses the site order `0,9,26,35,44,53,62,23,8,1,34,27,52,45,22,63`, with coordinates read low bit first and three consecutive indices per site. Each row gives three disjoint 14-index masks in hexadecimal:

| Mask A | Mask B | Mask C | Newly covered placements |
|---|---|---|---:|
| `4610660c00a6` | `11c190a2e400` | `882c01510b50` | 129 |
| `413213a903` | `e10a84081438` | `1e3408e04084` | 19 |
| `782160a08d0` | `e00c28007126` | `1871c0d50400` | 2 |
| `18803e6040c4` | `20ac01c3d10` | `e16500838022` | 2 |

Within each row the three horizontal sums are equal and have order at most two. For every placement, a row and a permutation of copies put both marks in the same block or both outside the blocks. All three block heights are then even; two must agree modulo four. Their union is a zero 28-set, independently of all height bits.

**Doubled seed.** With marked heights 1 and 3 and seed sum zero, I checked all 4,096 horizontal targets for each mark type: same site, different sites sharing a row or column, and sites sharing neither. Six even-height additions can be matched by deleting ten seed terms of the same sum for every nonaffine seed colouring: the available equal-sum switches, together with the seed parity equation, attained the required binary ranks \(23,24,24\) at every target. For affine colourings, either all six additions have even total residual height bit, or deleting one with odd residual leaves five with even total. The corresponding ten- and nine-term horizontal deletion layers both covered every target. At 49 terms the resulting uniform bound was \(N_{28}\ge49{,}504\). Even without imposing seed sum zero, a separate \(14+14\) computation gave \(N_{28}\ge270\) using only unmarked terms, allowing either mark among the additions.

**Sharpness at 37, not a counterexample at 49.** Use two copies of each \((e_a,e_b)\), where \(e_0=0\) and \(e_1,e_2,e_3\) are the standard basis of \(C_4^3\). Give the two origin copies heights 1 and 3 and all other seed terms height 0. Append five height-2 terms with horizontal base-four codes `986,3290,3866,4037,4058`, coordinate zero least significant. Unrestricted indexed counting gave \(N_{28}=0\) at length 37. Across **all 8,192** possible even-height sixth additions, the minimum was \(3{,}012\). Padding the 37-term object with twelve zeros instead gave **\(N_{28}=2{,}410{,}415{,}054\)** at length 49. This excludes the tested hypothesis, not a counterexample outside these families.
