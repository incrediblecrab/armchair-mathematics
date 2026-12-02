REPORT:

**No counterexample among the eight specified matroids.** Every dual Chow polynomial had only simple, strictly negative zeros. Moreover, each Pappus/non-Pappus pair had a common interlacer for its gamma polynomials. Unequal series lengths did not break interlacing: the same separators worked for all four rank-12 examples.

The computation retained exactly the copy-count vectors for which every available single-copy addition raised dual rank. It then applied Propositions 4.6–4.7 with containment multiplicity \(\prod_i\binom{b_i}{a_i}\). The table gives the resulting coefficients of \(G(y)\), **constant first**, where \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\). P includes the line \(789\); NP omits it.

| \((m_7,m_8,m_9)\) | Base | Rank | Flats | Coefficients of \(G\) |
|---|---|---:|---:|---|
| \((2,2,2)\) | P | 9 | 3370 | 116, 41319, 757615, 1821658, 352541 |
| \((2,2,2)\) | NP | 9 | 3506 | 124, 44971, 830833, 2006815, 389729 |
| \((2,3,4)\) | P | 12 | 28717 | 210, 634386, 54840989, 718825975, 1941587855, 861127453 |
| \((2,3,4)\) | NP | 12 | 30336 | 234, 724019, 62967163, 827483742, 2238650784, 994096649 |
| \((1,2,6)\) | P | 12 | 27589 | 180, 536568, 46537680, 614402471, 1672401225, 747299468 |
| \((1,2,6)\) | NP | 12 | 28534 | 192, 581325, 50645305, 670117017, 1826648419, 817074615 |
| \((4,4,4)\) | P | 15 | 235516 | 344, 8558723, 2845568969, 127257474914, 1352448347542, 3926283892809, 2725677661202, 208315231603 |
| \((4,4,4)\) | NP | 15 | 253722 | 408, 10491781, 3505108292, 156836509352, 1666574661258, 4837291740448, 3357745704461, 256623171433 |

**Exact root certificate.** In every row, the squarefree part of \(G\) had the full degree \(d\), and its Sturm variations at \((-\infty,0,+\infty)\) were \((d,0,0)\). The following rational separators give a shorter certificate directly checkable from the coefficients: for every polynomial of the indicated rank, its signs alternate from \(-\infty\) through the listed points to \(0\).

| Rank | \(d\) | Common separators |
|---:|---:|---|
| 9 | 4 | \(-4,-1/3,-1/17\) |
| 12 | 5 | \(-1,-1/3,-1/12,-1/74\) |
| 15 | 7 | \(-11,-1,-1/4,-1/10,-1/37,-1/289\) |

Each negative zero of \(G\) gives two distinct negative reciprocal zeros of \(H^*\); in rank 12 there is also one simple zero at \(-1\). Relaxing \(789\) increased every gamma coefficient in every pair, with constant-term increase exactly \(m_7m_8m_9\), but did not move any root across a common separator. This rules out the proposed parameters, not other series extensions or a counterexample to Conjecture 7.3 elsewhere.
