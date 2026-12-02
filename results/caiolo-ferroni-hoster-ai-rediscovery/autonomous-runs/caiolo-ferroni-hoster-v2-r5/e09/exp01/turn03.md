REPORT:

**No counterexample.** With or without the Pappus line \(789\), the dual Chow polynomial has five distinct negative zeros for \(k=2\) and eight for \(k=3\). This holds for **all positive integers \(a,b,c\)** in the specified row-block family, not just the requested sweep. The proposed root collision is ruled out in this family; Conjecture 7.3 remains open in general.

**\(k=2\): exact collision ratios.** Write \(N\) for the matroid without \(789\), \(P\) for the one with it, and \(Q=4g_0g_2/g_1^2\). The sweep maxima were:

| Matroid | Maximizing \((a,b,c)\), up to symmetry | Exact \(Q\) |
|---|---|---:|
| \(N\) | \((1,1,64)\) | \(40566147145102658/157265457664202281\) |
| \(P\) | \((1,8,8)\) | \(1676719691218112/6515182268789041\) |

Both maxima are below \(13/50\), well short of the collision threshold \(1\). At the maximizing \(N\) triple, the matched \(P\) ratio was \(119674305148363347/466444795921234321\). Adding \(789\) decreased the ratio in 16 of the 27 matched comparisons and increased it in 11; none tied.

**\(k=3\): exact Sturm counts.** At each of \((1,1,1),(1,8,64),(64,8,1)\), for both line choices, the squarefree part of \(G\) had degree four and Sturm variations \((4,0,0)\) at \((-\infty,0,+\infty)\). For example, with \(789\) present and every block of size four, the ascending coefficients of \(G\) were
\[
(20970901,\ 5652255824,\ 89887976898,\ 195012152816,\ 34714921669).
\]

**Certificate for all row sizes.** I enumerated flats by capped occupancy and one-element rank increases, then computed \(H^*=(B^{-1}Z)_{\hat0\hat1}\) using \(B_{uv}=(-1)^d(1+x+\cdots+x^d)\), \(Z_{uv}=(-x)^d\), and the binomial containment multiplicities. In each chain, a block’s size enters only at its transition from partial to full, through \(\binom{n_i}{h}\) with \(h<k\). Hence each gamma coefficient has degree at most \(D=3(k-1)\) **in each row parameter separately**. Exact forward differences on \(\{1,\ldots,D+1\}^3\) therefore determine its full expansion in the basis \(\binom{a-1}{i}\binom{b-1}{j}\binom{c-1}{\ell}\).

The table lists the sign tests in order from \(t=-\infty\) to \(t=0\). Every listed expression had **zero negative Newton coefficients and a positive constant coefficient**. The counts are per expression, after clearing denominators.

| \(k\) | Expressions certified strictly positive | Positive coefficients, \(N\) / \(P\) |
|---|---|---:|
| 2 | \(g_2,\ -G(-1/4),\ G(0)\) | \(44/44\) |
| 3 | \(g_4,\ -G(-1),\ G(-1/4),\ -G(-1/32),\ G(0)\) | \(141/135\) |

Thus the same rational cuts separate every pair of consecutive roots throughout the parameter range. Each negative \(t\)-root lifts under \(t=x/(1+x)^2\) to two distinct negative reciprocal \(x\)-roots; for \(k=2\) the remaining factor is \(1+x\).
