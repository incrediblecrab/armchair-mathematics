REPORT:

**No counterexample.** Four-bit parity forces agreement through three matching-edge omissions, but the fourth omission distinguishes the trees. The difference survives in the full stable specialization. For the proposed 81-vertex pair, the first unequal coefficient is \([q^{41}]\): **73 versus 85**.

| Construction | Vertices | First unequal weight \(j\) | \([q^j]\), even versus odd |
|---|---:|---:|---:|
| Five paired vertices per arm-pair chain (ten vertices per arm) | 81 | 41 | 73 vs 85 |
| Same, with a leaf at the hub | 82 | 43 | 26,162 vs 26,054 |
| Single terminal vertex instead of a terminal pair | 73 | 32 | 0 vs 1 |
| Two adjacent 73-vertex hosts; \(r=1,2,3,4\) leaves on the even versus odd hub | \(146+r\) | 65 | 1 vs 0 |
| Three-vertex full binary tip, without / with hub leaf | 89 / 90 | 40 / 42 | 1 vs 0 / 50 vs 53 |
| Seven-vertex full binary tip, without / with hub leaf | 121 / 122 | 48 / 50 | 0 vs 1 / 57 vs 54 |
| All 16 words; swap end-rooted and middle-rooted three-vertex path tips between parity classes | 177 | 80 | 0 vs 1 |

These are integer counts from the proper-coloring definition: through weight \(j\), only colors \(0,\ldots,j\) can occur. The bouquet certificate extends to **every \(r\ge1\)**. At weight 65, all 64 routed pairs must use \(0,1\), the adjacent hubs must use \(0,1\), and every bouquet leaf must be 0. This forces the bouquet-bearing hub to be 1. Routing then permits exactly one coloring when that hub is even and none when it is odd.

**Increasing the routing depth cannot rescue the paired-tip family.** Let \(d\) be the word length, \(k=2^{d-1}\) the arms per tree, and \(M=k(d+1)\) the number of arm pairs. Write \(\Delta S\) for even minus odd. For every \(d\ge3\), with \(\epsilon_d=6(-2)^{d-3}\), the first differences are
\[
[q^{M+1}]\Delta S_{\rm bare}=\epsilon_d,\qquad
[q^{M+3}]\Delta S_{\rm matched}=-\tfrac32(k-2)\epsilon_d.
\]
At those same respective weights, depths 1 and 2 give differences \((2,3)\) and \((-3,-2)\), so they are excluded too.

The all-depth result uses an exact transfer, not extrapolation. Let \(T_h(x)\) count tail colorings conditional on incoming color \(h\), with \(x\) recording weight above one per pair. Prepending a bit sums \(x^{a+b-1}T_{a}(x)\) for bit 0 or \(x^{a+b-1}T_b(x)\) for bit 1 over \(a\ne h,\ b\ne a\). Modulo \(x^3\), only colors \(0,\ldots,3\) are needed. Writing \(u_h=[x]T_h,\ v_h=[x^2]T_h\), the signed sum over words of \((1,u_0,u_1,u_2,u_0^2+u_1^2,v_0+v_1)\) is \((0,6,-6,0,-18,3)\) at depth 3. The signed transfer multiplies this vector by \(-2\); the unsigned sum of \(u_0-u_1\) is \(-3k\). Multiplying arms conditional on hub color gives the displayed coefficients.

For four-bit routing, the full-specialization screen also separated **all 486 bare comparisons, all 486 matched-hub comparisons, and all 48,671 same-order tip swaps** using rooted tips of orders 1–9. Each comparison separated at both \(q=3\) and \(q=243\) modulo \(998244353\), with all denominators invertible. The leading term alone separated 439 bare comparisons but **none** of the 486 matched-hub comparisons. Thus matching the hub genuinely conceals the leading difference; it does not produce equality. These results support Conjecture 2.11 without proving it.
