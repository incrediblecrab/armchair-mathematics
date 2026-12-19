REPORT:

The \(s=15\) affine-square hypothesis with the specified order-7 action is **ruled out**. The exact maximum is **2 compatible orbits**, even before signing. Both orbits can be signed together, giving 14 of the required 105 nonpencil factors and covering 56 of the 420 cycles.

Of 1,505 partitions into four affine planes, 840 admitted cycle choices with eight distinct edge directions. These gave 7,560 factors in 1,080 orbits. Only 34 orbits met the two-edge intersection requirement internally, and only **two unordered pairs** of those orbits were compatible across all translates. A compatible triple would require three such pairs, so none exists. The rectangle XOR system was consistent for 28 of the 34 individual orbits.

A pair attaining the signed maximum is reproducible from these seeds. Label vertices \(8b+x\), representing \(x\in\mathbb F_8\) in the polynomial basis modulo \(T^3+T+1\), and develop each seed by \(x\mapsto Tx\).

| Seed cycles | Reversal masks for translates \(0,\ldots,6\) |
|---|---|
| `(0,1,9,8) (2,5,11,12) (3,6,10,15) (4,7,13,14)` | `10,4,8,2,0,10,14` |
| `(0,8,1,9) (2,7,11,14) (3,4,10,13) (5,6,12,15)` | `12,2,6,12,10,4,0` |

In each translate, start each cycle at its least vertex with its smaller neighbor second, then sort the four cycles by least vertex. Mask bit \(j\), counting from zero, reverses cycle \(j\). Sign an ascending directed edge \(+1\) and a descending one \(-1\). With the 16 pencil rows included, the resulting \(30\times121\) partial matrix verified exactly \(WW^\top=16I\) and \(|W||W|^\top=14I+2J\).

This is a partial certificate, not a counterexample. The exclusion is exact for this construction; it does not decide unrestricted existence at \(s=15\) or Payne’s conjecture.
