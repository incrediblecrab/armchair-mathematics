REPORT:

**The hypothesis works; no counterexample to the conjecture was found.** Sixteen rank-one sextuples gave 39 usable sextuple–prime certificates. Together they exclude **28,918 distinct masks** from one regenerated pool of 64,509, leaving 35,591. In every counted certificate, the sextuple alone passes the translate test at the prime used; it is the larger mask that forces reduction to infinity.

**One explicit exclusion.** Take \(p=19\) and
\[
S=\{0,1,12,22,51,53\},\qquad
H=\{0,1,2,5,7,12,16,22,26,35,51,53,56\}.
\]
Testing both scalar square classes and all 19 translates gives exactly one possibility for \(S\): \(i+4\) must be a square modulo 19, allowing zero. This is genuinely possible over \(\mathbb Q_{19}\): the six terms of \(308+i\) are \(308,309,320,330,359,361\); the first five are square units and the last is \(19^2\). But the additional index **56** gives \(56+4\equiv3\pmod{19}\), a nonsquare. Thus any rational progression realizing \(H\) would have \(x=a/q\notin\mathbb Z_{19}\).

Here is the arithmetic certificate ruling that out. On \(y^2=\prod_{i\in S}(x+i)\), put \(L=713592,\ X=L/x,\ Y=L^2y/x^3\). The odd model has roots \((-713592,-59466,-32436,-13992,-13464)\). Split 2-descent on four square-class coordinates gives **48 columns and 43 independent constraints**. At the places \(\infty,2,3,5,7,11,13,17,29,31,41,53\), the cumulative constraint ranks are \(2,8,12,16,20,24,28,32,36,40,43,43\). Subtracting the four dimensions of rational 2-torsion gives rank at most one.

Let \(D=[(0,L^2)-\infty]\) on the odd model. The Mumford pairs of \(4D,62D\), in ascending coefficient order modulo \(19^3\), are respectively
\[
((1796,42,1),(422,5820)),\qquad
((5653,5742,1),(384,6827)).
\]
They agree modulo 19. The traced integrals of \(dX/Y,X\,dX/Y\) between them are \((I,J)\equiv(2242,3933)\pmod{19^3}\). This nonzero logarithm proves rank exactly one. On the original model the normalized annihilator is \((u+x)\,dx/y\), with \(u=-LI/J\equiv18\pmod{361}\). In \(t=1/x\) its constant coefficient is a unit at either infinity, so its integral has only the known infinity as a zero in each disk. **No finite progression realizes \(H\).** This excludes a mask, not a progression beating the benchmark.

The complete counted results follow. In `p:u`, the primitive differential is \((u+x)\,dx/y\), with \(u\) recorded modulo \(p^2\). “New” counts masks not excluded by earlier rows, including translated and reflected placements.

| Sextuple | Descent columns/constraints | \(p:u\) | New |
|---|---:|---|---:|
| 0,2,13,18,31,53 | 44/39 | 19:148, 23:198 | 9,815 |
| 0,2,13,18,41,53 | 44/39 | 19:79, 29:230, 31:946 | 2,454 |
| 0,2,13,27,41,53 | 40/35 | 19:120, 29:725, 31:621 | 2,021 |
| 0,2,13,31,41,53 | 48/43 | 19:50, 23:482 | 208 |
| 0,2,13,18,48,53 | 40/35 | 19:282, 29:489, 31:568 | 421 |
| 0,1,12,22,51,53 | 48/43 | 19:18, 23:141 | 1,506 |
| 0,1,22,35,40,53 | 40/35 | 19:265, 23:420, 29:786 | 358 |
| 0,2,13,18,31,52 | 40/35 | 19:321, 23:402 | 511 |
| 0,2,13,31,46,53 | 48/43 | 19:174 | 382 |
| 0,2,27,38,41,53 | 44/39 | 23:419, 29:98, 31:211 | 594 |
| 0,1,12,15,51,53 | 44/39 | 23:122, 29:62, 31:696 | 16 |
| 0,1,12,17,30,51 | 36/31 | 19:204, 23:197, 31:424 | 7,083 |
| 0,2,18,27,31,51 | 40/35 | 19:228 | 346 |
| 0,5,22,35,40,53 | 40/35 | 19:173, 23:66, 29:799 | 52 |
| 0,2,27,31,48,53 | 48/43 | 19:339 | 0 |
| 0,1,12,37,40,52 | 36/31 | 19:351, 23:305, 29:582, 31:410 | 3,151 |

**Pool and scope.** Start with all 948,465 thirteen-index masks in \([0,56]\) sharing at least ten hits with \(1+24i\). Remove masks containing a four-term arithmetic progression, masks violating the short subprogression bounds through length 51, and masks containing any of the 124 placements of the eight previously reported sextuples. The resulting 64,509 masks, encoded as sorted little-endian `uint64` bitsets, have SHA-256 `455d66388d200bcc81f549f16c75c5e2bb8bcd3ec69e9db5a54ed915176f6c7a`. The 28,918 excluded masks have digest `c4ff36dfc3d9da7efcff1ec9b2324023278e60427c3a77e61dd8b9b552712b44`.

The strongest evidence that the full mask adds information comes from rows **6, 13, 14, 15 and 16**: their sextuples pass the translate test at **every** odd prime where their six indices are distinct. This was checked directly through 1300; above that, the degree-32 square-ratio cover has genus 17, and the Hasse–Weil lower bound exceeds its 32 points over infinity. These five rows exclude 21,097 distinct masks, including **3,791 containing no placement of any of the other eleven shapes**. Even restricting to masks spanning all 57 positions and satisfying the reported length-54 bound and length-52 rigidity conditions, 500 such exclusions remain.

The method therefore gives additional all-height exclusions. The pool is benchmark-biased, not exhaustive or identified with the historical survivors. The exact benchmark remains \(Q(57;24,1)=12\); no progression with 13 hits was produced, and equality at length 57 is not settled.
