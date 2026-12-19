REPORT:

**The diagonal \(PGL(2,7)\) action at \(s=15\) is excluded.** The exact upper bound is **0 oriented permutations**, versus the 210 required by Proposition 2.13. This gives no counterexample to Payne’s conjecture and does not exclude other actions at \(s=15\).

On both copies of \(\mathbf P^1(\mathbf F_7)\), take the fixed-point-free involutions \(h_c(z)=c-1/(z-c)\) for \(c=0,1,2\), interchanging \(c\) and \(\infty\). The exact centralizer enumeration gave these survivor counts; the last three filters are cumulative.

| Generator type | Raw | No 1- or 2-cycles | After \(h_0\) | After \(h_1\) | After \(h_2\) |
|---|---:|---:|---:|---:|---:|
| \(2^8\) | 10,321,920 | 2,956,688 | 2,956,688 | 152 | 0 |
| \(1^4 2^6\) | 1,105,920 | 79,440 | 944 | 0 | 0 |
| \(1^4 3^4\) | 46,656 | 7,116 | 804 | 0 | 0 |
| \(1^2 7^2\) | 196 | 0 | 0 | 0 | 0 |

**Certificate.** For any candidate \(p\), its agreements with \(h_c p h_c^{-1}\) occur in pairs \(\{x,h_c(x)\}\). The conjugate therefore cannot agree with \(p\) exactly once. By invariance and Proposition 2.13(iii), each \(h_c\) must preserve \(\{p,p^{-1}\}\) under conjugation. But the computed product \(h_0h_1h_2\) is \(T:z\mapsto z+4\) on both copies. Its order is seven, so it cannot interchange the two members of that pair. Hence \(p\) commutes with \(T\) and must permute its two fixed letters, the two copies of \(\infty\). This forces a 1- or 2-cycle in \(p\), contradicting Proposition 2.13(ii).
