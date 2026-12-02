REPORT:

**Every bridge pairing in the proposed family is \((1,1,2,3)\)-packing colourable**, for all odd lengths \(n_L,n_R\ge5\) and all root choices. The split \(t=(0,1,1,2)\) on the left and \(s-t=(1,0,1,1)\) on the right works for every pair. This rules out the hypothesis as a source of counterexamples; it does not settle the general question.

Exact SAT search through odd \(n=81\) tested 78 rooted lobes and all 3,081 unordered pairs, including self-pairings. Reflection identifies root \(u_{n-1}\) with \(u_1\). The exact tables, in lexicographic order of \(t\), are:

- **\(n=5\), either root:** `111111101110 111111101110 111111101110 111100000000`. Independent enumeration of all \(4^9\) assignments found 44 valid labelled colourings per root and reproduced all 48 bits.
- **Every odd \(n\ge7\), either root:** \(F_L(t)=1\) exactly when at least one coordinate of \(t\) is zero. Thus there are **22, 28, or 36** compatible splits according as two, one, or neither of the lobes have length 5.

**Certificate for all lengths beyond the search.** A zero coordinate is necessary because the root needs a colour. For sufficiency, the words below realize the maximal threshold with \(t_j=0\) and \(t_i=s_i\) for \(i\ne j\). Swapping colours 0 and 1 covers \(j=1\); decreasing thresholds preserves feasibility. Each cell gives the outer and inner colour words in index order: repeat the bracketed block \(h\) times, and omit \(u_0\), marked `-`.

| Root | \(j\) | \(n=7+4h\): outer / inner | \(n=9+4h\): outer / inner |
|---|---:|---|---|
| \(u_1\) | 0 | `-0[1230]12301` / `21[0011]00110` | `-0[1230]1010312` / `11[0011]0221100` |
| \(u_1\) | 2 | `-2[1023]10103` / `10[0110]01221` | `-2[1023]1010102` / `30[0110]0122011` |
| \(u_1\) | 3 | `-3[1023]10130` / `10[0110]01221` | `-3[1023]1010102` / `10[0110]0122031` |
| \(v_0\) | 0 | `-1[0321]03102` / `00[1100]12011` | `-1[0321]0101320` / `00[1100]1220011` |
| \(v_0\) | 2 | `-3[0213]02101` / `21[1001]10012` | `-3[1023]1203102` / `20[0110]0110011` |
| \(v_0\) | 3 | `-1[0213]01010` / `30[1100]12201` | `-2[1023]1010101` / `30[0110]0122013` |

Exact shortest-path checks verified every row for \(h=0,1,2,3,4\). For \(h\ge5\), any violation has a witnessing path of length at most three, so its at most four vertices miss an entire repeated block. Deleting that block and reindexing preserves the path, its colours, and the root: ordinary indexed edges step by at most two columns, and the added edge stays at the seam. A violation would therefore persist at \(h-1\), eventually contradicting the finite checks.
