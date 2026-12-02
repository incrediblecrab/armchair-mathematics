REPORT:

**No counterexample.** The two triple switches interact despite preserving every singleton and pair rank. But for all four switch states and every block-size vector \(n\ge(3,5,5,3,8)\) componentwise, the rank-13 matroid has **12 distinct negative dual Chow zeros**. Increasing the block sizes cannot produce a counterexample in this regime.

Here are the exact coefficients of \(G_{st}(y)\), in ascending degree. State \(1\) means using the triple slot and three singleton slots. For both requested vectors, exchanging blocks 1 and 4 gives \(G_{01}=G_{10}\).

| \(n\) | \(st\) | \((\gamma_0,\ldots,\gamma_6)\) |
|---|---|---|
| \((3,5,5,3,8)\) | 00 | 1224296, 6633437948, 847191081474, 16300838862032, 70441720209643, 65473768381199, 6275904867192 |
| | 01, 10 | 1291384, 7024649138, 898794255178, 17312744076514, 74870329452008, 69627586218236, 6676772023084 |
| | 11 | 1321416, 7207285878, 923362101948, 17800310173420, 77022647520988, 71660160581373, 6874045654136 |
| \((3,7,5,3,12)\) | 00 | 47501388, 239468584788, 29550056830939, 555397456457682, 2356006411320052, 2155716003866959, 203789307584484 |
| | 01, 10 | 48358772, 244101571688, 30140151757011, 566706670342275, 2404638026211276, 2200669506418695, 208073068979739 |
| | 11 | 48848182, 246796289230, 30486430550885, 573377418104966, 2433424430521622, 2227349756760731, 210620999745074 |

The constant coefficient of \(G_{11}-G_{10}-G_{01}+G_{00}\) is **\(-37056\)** and **\(-367974\)**, respectively. In fact, all seven mixed coefficients are strictly negative at both vectors. Thus the interaction survives flag summation.

**Exact root certificate.** In all eight tests, \(G\) had squarefree degree 6 and Sturm variations \((6,0,0)\) at \((-\infty,0,+\infty)\). Independently, I inverted the reduced sign-twisted reverse characteristic kernel at \(x=2,\ldots,14\). All 13 exact values agreed with \(\sum_j\gamma_j x^j(1+x)^{12-2j}\), determining \(H^*\) since its degree is at most 12. Its squarefree degree was 12 and its Sturm variations were \((12,0,0)\).

**Why the exclusion extends to unbounded sizes.** Put \(k=(3,5,5,3,8)\). In a flat, block \(i\) is either whole or has count \(a_i<k_i\): \(k_i\) elements already span the block. I enumerated flat types by the prescribed single-increment rank test and counted flags with multiplicities \(\binom{b_i}{a_i}\) for partial-to-partial inclusions and \(\binom{n_i}{a_i}\) for partial-to-whole inclusions. Each block becomes whole only once along a flag. This gives the Theorem 4.9 gamma sum in a binomial basis, which I shifted by Vandermonde to \(\prod_i\binom{n_i-k_i}{\ell_i}\), \(0\le\ell_i<k_i\).

For every state, the signs of \(G\) at the following points alternate as shown:

| \(y\) | \(0\) | \(-1/2048\) | \(-1/64\) | \(-1/8\) | \(-1/4\) | \(-1\) | \(y\to-\infty\) |
|---|---|---|---|---|---|---|---|
| sign | \(+\) | \(-\) | \(+\) | \(-\) | \(+\) | \(-\) | \(+\) |

After applying the indicated sign, **every shifted-basis coefficient was nonnegative and the \(\ell=0\) coefficient was strictly positive**, using the leading coefficient for the last column. Hence the signs hold for every integer \(n\ge k\), not just the samples. The six intervals each contain one negative gamma root, exhausting the degree. Each gives two distinct negative reciprocal zeros of \(H^*\) via \(x+x^{-1}=1/y-2\). This rules out the tested mechanism in the stated regime, not a counterexample to Conjecture 7.3 elsewhere.
