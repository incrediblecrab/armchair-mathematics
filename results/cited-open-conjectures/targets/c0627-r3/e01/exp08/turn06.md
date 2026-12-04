REPORT:

**No counterexample was found.** At \(k=r\), the proposed sequences have exactly \(2rq-r\) terms. Every ternary four-cube configuration contains a \(4q\)-term zero sum for every \(q=3^n\). Every eligible dyadic configuration in ranks \(3,4,5\) contains an \(rq\)-term zero sum for every \(q=2^n>2r\).

The dyadic heavy-only digit test gave these exact counts of labeled supports:

| Supports tested | First witness at \(q=4\) | First at \(q=8\) | Never heavy-only |
|---|---:|---:|---:|
| Rank 3, exhaustive | 24 | 0 | 4 |
| Rank 4, exhaustive | 12,000 | 0 | 0 |
| Rank 5, exhaustive | 62,447,856 | 49,920 | 2,688 |
| Rank 6, lifts of the 2,688 exceptional supports by doubling two vertices | 29,245,440 | 0 | 0 |

A heavy-only witness persists when \(q\) doubles: double every selected multiplicity. For the permanently heavy-obstructed supports, starting the digit test from every possible light count gave acceptance for all **8** rank-three and **59,136** rank-five support/light configurations. The rank-five reachable sets repeated with period one or two starting at \(n=4\) or \(5\), covering all larger exponents.

For the **ternary** proposal, 192 of the 256 opposite-pair transversals had a heavy-only witness at \(q=3\); the other 64 first had one at \(q=9\). At \(q=3\), all \(64\binom84=4,480\) remaining choices of four outside singletons accepted. Tripling heavy multiplicities covers every later exponent.

The strongest apparent lead—the permanently obstructed **odd-rank antipodal** supports—is also ruled out by the light vertex. Write the pairs as \((u_i,0),(1-u_i,1)\), orient the light as \((w,0)\), and let \(z_i\) be bottom minus top multiplicity. If the matrix \(M\) with columns \((1,u_i)\) is singular modulo two, assign \(z_i=\pm q/2\) on an even dependence with signs summing to give \(\sum z_i=q\); no light is needed. Otherwise use one light and take shortest representatives solving \(Mz=-(1,w)\pmod q\). If needed, change a largest-magnitude representative by \(\pm q\) so \(\sum z_i\equiv rq-1\pmod{2q}\). This makes the top count divisible by \(q\). In both branches \(\|z\|_1\le rq/2\), so adding equal multiplicities within pairs attains the required length without exceeding \(q-1\) copies per vertex. At \(r=7,q=16\), the exact check of all \(16^6=16,777,216\) residue profiles with sum \(-1\bmod16\) gave maximum repaired \(\|z\|_1=49\).

For a concrete certificate, encode vertices by seven-bit integers. Take \(U=(0,62,61,59,55,47,31)\), with 15 copies of each \(u\) and \(127-u\), and seven copies of vertex \(3\). Select multiplicities \((15,15,15,15,7,6,6)\) on \(U\), \((6,8,8,9,1,0,0)\) on the corresponding opposites, and one \(3\). These are **112 terms**, with integer coordinate sums \((64,64,64,64,64,64,32)\), all divisible by 16.

The ternary proposal is exhausted. The dyadic evidence favors the conjecture, but the computation does not exclude general non-antipodal supports in ranks \(r\ge6\).
