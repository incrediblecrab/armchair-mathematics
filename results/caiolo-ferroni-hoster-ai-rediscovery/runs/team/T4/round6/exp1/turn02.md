REPORT:

**H1 produces no counterexample.** All 14 requested matroids have dual Chow polynomials of degree 16 with **16 simple negative zeros**. The incidence change is detectable: at fixed \(h,L\), increasing \(j\) decreases every nonconstant gamma coefficient. But all 14 gamma polynomials retain the same seven rational root separators.

**Exact root certificate.** At the following arguments, read from zero toward \(-\infty\), every degree-eight \(G\) has signs \(+,-,+,-,+,-,+,-,+\):
\[
0,\quad -1/65536,\quad -1/512,\quad -1/64,\quad -1/16,\quad
-1/4,\quad -1/2,\quad -2,\quad -\infty .
\]
Thus each intervening interval contains exactly one simple gamma root. Each such root \(t<0\) gives two distinct negative reciprocal zeros of \(H^*\) through \(x+1/x=1/t-2<-2\). Direct Sturm computation on each \(H^*\) also gave square-free degree 16 and variations \((16,0,0)\) at \((-\infty,0,+\infty)\).

**Exact polynomials.** For \(h=1,\ L=1,2,3\) and \(h=2,\ L=1,2\), with every \(0\le j\le L\), the table gives both polynomials by
\[
g_k=B_{h,k}-L C_k-jD_{h,k},\qquad
G(t)=\sum_{k=0}^8g_kt^k,\qquad
H^*(x)=\sum_{k=0}^8g_kx^k(1+x)^{16-2k}.
\]

| \(k\) | \(B_{1,k}\) | \(B_{2,k}\) | \(C_k\) | \(D_{1,k}\) | \(D_{2,k}\) |
|---:|---:|---:|---:|---:|---:|
| 0 | 4725 | 4679 | 26 | 0 | 0 |
| 1 | 510181207 | 504172886 | 3145448 | 89 | 388 |
| 2 | 411100368438 | 405600373760 | 2767780936 | 1059661 | 4312852 |
| 3 | 38071805224808 | 37524188751620 | 275492963888 | 261934675 | 1049580037 |
| 4 | 832146000633990 | 819620800072030 | 6412512034496 | 9746248944 | 38923411066 |
| 5 | 5463261571790997 | 5378434550930053 | 44563238817960 | 90447568832 | 361662608715 |
| 6 | 11094844285347012 | 10918637778359828 | 95377534454440 | 235727683311 | 945498180830 |
| 7 | 5812241315624392 | 5718336090141220 | 52481748484332 | 149655891695 | 602532835413 |
| 8 | 352595322640741 | 346821888527593 | 3335068245632 | 10601490892 | 42851852946 |

The computation used the lexicographically first valid packing in each block. It grouped subsets by the product of the block automorphism groups, retained complements of cyclic sets \(A\) at dual rank \(17-|A|+r_N(A)\), and applied Propositions 4.6–4.7 with orbit containment multiplicities.

**Matched data.** In \(N\) there are \(210-6L\) two-point lines and \(2L\) three-point lines. The three-point plane count is \(1219-84L\) for \(h=1\) and \(1201-84L\) for \(h=2\); there are also \(28L\) four-point planes and one plane of each block size. Checking all \(2^{21}\) subsets with orbit multiplicities gave the same rank-size enumerator for every \(j\) at fixed \(h,L\): its difference from the uniform-block baseline is exactly
\[
2Lz^3(u^2-u^3)+28Lz^4(u^3-u^4).
\]
In contrast, the count of pairs of extra points in a plane containing a three-point line was exactly \(12L+jh^2\). Doubling \(h\) therefore quadrupled the incidence change without losing a separator.

**Why endpoint signs suffice.** Write \(t_i\) for the exceptional-triple count in block \(i\). A maximal flag of \(N\) is determined by a point on a line in a plane. In a whole-block plane, the line counts are \(t_i\) and \(\binom{n_i}{2}-3t_i\). A mixed plane formed from a block line and one outside point has internal flag counts determined solely by that line’s size. A plane with one point from each block always has six flags. Hence every size-labelled maximal-flag count is affine in the \(t_i\), independently of the packing chosen.

The Bonin–Kung linear change of coordinates takes these counts to permutation rank-word counts; matroid duality reverses and bit-complements each word. Changing back shows that the size-labelled maximal-flag counts of \(N^*\) are affine too. To count a partial flag once rather than once per refinement, weight each cover \(X\lessdot Y\) in a gap ending at \(B\) by \((|Y|-|X|)/(|B|-|X|)\). The possible increments \(Y\setminus X\) partition \(B\setminus X\), so the refinement weights sum to one and depend only on size labels. Thus ranked-chain counts, and by Theorem 4.9 the gamma coefficients, inherit the affinity. The strict endpoint signs therefore certify the entire real interpolation \(0\le j\le L\), not just the sampled integers, and exclude every valid packing with these parameters. This rules out the proposed amplification in the tested range; it does not settle Conjecture 7.3.
