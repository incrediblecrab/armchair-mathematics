REPORT:

**The joint end-gain test excludes 0 of 91 unresolved \(a=19\) patterns at 89 blue edges and 0 of 91 at 90.** No counterexample was found. The test is redundant with the peeling bound, not merely too weak on the examples tried.

| Blue edges | End-mask pairs passing joint gain | Passing local peeling constraints | Passing both |
|---:|---:|---:|---:|
| 89 | 2,692,208 | 1,129,272 | 1,129,272 |
| 90 | 311,976 | 112,086 | 112,086 |

These counts use the 13-start branch’s local restrictions: no red \(K_4\) on vertices \(1,\ldots,6\) and no red triangle on \(19,\ldots,24\). The reason for the equality in the last two columns is structural. In the row-minimum, column-maximum, row-minimum, column-minimum peeling sequence, prepending vertices leaves the old row-slot deficits unchanged. A left extension can therefore gain more than \(4t\) edges only by filling previously missing column slots. Likewise, right gain is bounded by the missing row slots. The prefix’s missing column slots and the suffix’s missing row slots already count separately toward \(90-e_B\).

**One explicit end pair survives every pattern at both budgets.** Use blue masks `0x70ff` on \(1,\ldots,6\) and `0x572e` on \(19,\ldots,24\), with the least significant bit for the first lexicographic pair; give vertex 25 exactly the blue neighbours \(19,\ldots,24\). Direct six-set enumeration gives maximum added blue-edge counts **\(0,4,8\)** for \(t=0,1,2\) at either end, so both gains are zero. For every choice of two omitted AP₄ starts from \(\{2,\ldots,15\}\), this same pair had a budget-exact 25-vertex completion with exactly the prescribed starts in \([18]\) and no blue AP₆. Those completions relaxed the global red \(K_5\) condition; they are not Ramsey witnesses.

The full-colouring searches at both budgets returned `UNKNOWN`. Thus the proposed gain test gives no downward refutation and leaves \(25\le R_{\mathrm{ord}}(K_5,\mathrm{AP}_6)\le26\), with conjectured value \(26\).
