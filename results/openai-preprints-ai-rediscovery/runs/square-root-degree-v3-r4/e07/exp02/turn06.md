REPORT:

Neither `answer_P` nor `answer_notP` was proved. Across 28,544 beam-search expansions from majority-seven and dictator on 16 and 18 coordinates, the best realized score was **\(K=64L=140\)**, below the required 170. The two nonempty dictator traces in Output 1 attain 140 with every singleton coefficient nonzero; the truth-table checks found antipodality and degree exactly seven.

**A 16-coordinate invariant narrows the search.** Let \(r_j\) count minus outputs at inputs with exactly \(j\) negative coordinates. Every trace from either seed satisfies
\[
825K+946r_1+54r_5+4r_6=139468+4104r_0.
\]
Indeed, if the positive cylinder being flipped fixes \(w\) negatives, then
\[
\Delta K=2w-8,\qquad
\Delta r_j=\binom8{j-w}-\binom8{j-(8-w)},
\]
with out-of-range binomials zero. Substitution gives zero change in the invariant for \(w=0,1,2,3,4\); the other four changes are their negatives. The initial \((K,r_0,r_1,r_5,r_6)\) is \((140,0,0,336,1456)\) for majority and \((64,0,1,1365,3003)\) for dictator.

Consequently, if \(r_0=0\), then \(825K\le139468\), so the even integer \(K\) is at most 168. If \(r_0=1\), then \(K\le174\), but equality would require \(946r_1+54r_5+4r_6=22\), which is impossible. Thus **every 16-bit crossing must end at 170 or 172 with the all-positive input negative**. From either seed it must previously have made a \(w=0\) flip, losing eight score units in that move.

**The shortest shell-level escape from majority is not directly realizable.** The shell relaxation allows flip weights \([2,5,5,5]\), taking \(140\) to \(142\). In fact, after one flip from unmodified majority-seven, two consecutive strictly improving flips are impossible.

To see this, let \(O\) be the seven majority coordinates and \(D\) the initially positive cylinder flipped to negative. Its fixed-positive set \(D_+\) contains at least four members of \(O\). Every subsequent strictly improving flip creates negatives only at weights at least five. Thus, throughout a run of such flips, every currently negative vertex of weight at most four that was originally positive lies in \(D\).

Let \(H\) be the negative cylinder that an improving flip would turn positive. Its fixed-negative set \(N\) has size at most three. The vertex with precisely \(N\) negative is originally majority-positive, so it lies in \(D\). In particular \(D_-\subseteq N\). If \(H\) fixes all of \(D_+\) positive, the two cylinders have width eight, forcing \(H=D\). Otherwise choose \(i\in D_+\) not fixed positive by \(H\). It is free in \(H\), since \(N\) is disjoint from \(D_+\). The vertex with negatives \(N\cup\{i\}\) is in \(H\) but outside \(D\). It must therefore have been originally negative. This forces all four negatives to be in \(O\), and hence \(N=O\setminus D_+\). So **every non-undo improving move needs the same negative vertex**, the one with negative set \(O\setminus D_+\). The first such move turns that vertex positive, blocking both a second such move and the undo \(H=D\). If the first move instead undoes \(D\), it restores majority, which has no improving move. This obstruction does not rule out intervening neutral moves.

The strongest arithmetic screens run still left these counts of candidate **(endpoint shell profile, last-flip weight)** pairs, not realized traces:

| Coordinates | \(K=170\) | \(K=172\) | \(K=174\) | \(K=176\) |
|---:|---:|---:|---:|---:|
| 16 | 126 | 28 | 0 | 0 |
| 17 | 603 | 237 | 51 | 0 |
| 18 | 1884 | 844 | 243 | 3 |

The 18-bit counts use the weaker single-coordinate screen, without the final coupled-fold and Parseval tests. The line remains open: shell counts can permit successive moves whose required monochromatic cylinders are incompatible, while the actual search stalling at 140 is not an upper bound.
