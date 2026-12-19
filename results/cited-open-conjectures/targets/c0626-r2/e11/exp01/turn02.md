REPORT:

**The triangle hypothesis holds for all three profiles.** Every planar target is attained in exactly 14 picks, including when projected sites coincide. This rules out a 58-term counterexample in \(C_5^7\) with support 17 and eleven full sites of affine rank six.

| Residual capacities | Height patterns up to symmetry | Triples needing the full residue check | Misses |
|---|---:|---:|---:|
| \((3,3,3,3,1,1)\) | 268 | 3,881 | 0 |
| \((3,3,3,2,2,1)\) | 659 | 3,152 | 0 |
| \((3,3,2,2,2,2)\) | 268 | 451 | 0 |

The search covered all 25 planar targets. For a selection of \(j\) extras with height sum zero, the target determines three least residues \(r_0,r_1,r_2\): the required numbers of copies of the triangle vertices. The exact test is \(r_0+r_1+r_2=14-j\). A shortcut certifies a hit when \(6\le j\le10\) and one residue equals \(10-j\): the other two sum to \(4\bmod 5\), and their integer sum is at most 8, so it is exactly 4. All 7,484 row–target triples left by this shortcut passed the exact test.

The **minimum indexed count is exactly one** for each profile. To attain it, place residual sites of total capacity four at \(e_3\) (use \(3+1,\ 3+1,\ 2+2\), respectively) and the other ten extras at zero. Including the triangle gives \(0^{[14]}e_1^{[4]}e_2^{[4]}e_3^{[4]}\). A zero sum uses no \(e_i\), so its only 14-term choice is all fourteen zeros.

In the original group, the four correcting pairs use 16 picks. After translating a triangle vertex to zero, the required quotient target lies in the triangle plane, so the verified 14-pick completion gives \(N_{30}>0\). This case therefore supports the conjecture; it does not settle it in general.
