REPORT:

**No counterexample exists in the proposed family.** Every 383-term sequence supported on \(\{0,1\}^3\times C_2^2\) in \(C_{64}^3\oplus C_2^2\) has \(N_{192}>0\), with arbitrary tag multiplicities. This exhausts the hypothesis at \(k=3\); it does not settle the unrestricted conjecture.

Using the 64-to-192 implication, the exact indexed-term recurrence left **21, 4, and 0** fiber signatures avoiding a 64-sum at sizes 64, 65, and 66, respectively. Thus every remaining fiber had size at most 65. The first screen tested all **1,424** quotient profiles with counts \(8t_v\), \(0\le t_v\le7\), using tag zero whenever \(t_v>0\) and \(a_v\ge8t_v+2\). Only **392** ordered capacity boxes remained, in **16** cube-symmetry orbits.

For the remaining boxes, number the vertices \(0,\ldots,7\) in binary, with antipodes \(0,7\) distinguished. Pool each middle vertex \(v=f\mathbin\oplus i\) with its neighbor \(f\in\{0,7\}\), where \(\{i,j,k\}=\{1,2,4\}\). Taking \(u,64-u\) terms from \(f,v\), use counts \(y-u,y\) at \(f\oplus j\) and its antipode, and \(z-u,z\) at \(f\oplus k\) and its antipode, with \(z=64+u-y\). All **1,032** box/orientation/\(u\) checks admitted an even \(y\) with all four padding counts interior; the minimum interval width was **23**. Each profile has length 192 and all three coordinate sums divisible by 64.

Let \(V_v\) be the tag-difference space at \(v\), and \(H_v\) the sum of those spaces at its four padding vertices. The padding tags realize \(H_v\) translated by \(u\) times a fixed tag. Hence, after a fixed tag shift at \(f\), any pooled 64-sum modulo \(H_v\) completes the profile. The exact local recurrence forces a 64-sum at size \(64+r\) in affine tag dimension \(r\). Applying this to the pool, and separately to \(v\) alone, shows that avoidance requires
\[
a_f+a_v\le65-\dim H_v,\qquad
a_v\le63+\dim((V_v+H_v)/H_v).
\]

The six pools therefore each have size at most 65. Their sizes sum to \(383+2(a_0+a_7)\), so \(a_0+a_7\le3\). Enumerating all \(5^6\) assignments of middle tag-difference spaces gave the following exact maxima **under the two necessary bounds**:

| Unordered \((a_0,a_7)\) | \((0,0)\) | \((0,1)\) | \((0,2)\) | \((0,3)\) | \((1,1)\) | \((1,2)\) |
|---|---:|---:|---:|---:|---:|---:|
| Maximum total length | 382 | 381 | 380 | 378 | 382 | 381 |

None reaches 383. The six-, seven-, and eight-occupied-vertex cases all have zero survivors.
