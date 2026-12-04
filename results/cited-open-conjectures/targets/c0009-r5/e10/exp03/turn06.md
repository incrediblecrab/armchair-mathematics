REPORT:

**All four proposed joins are impossible.** The published seed was unavailable offline, so I tested the stronger statement with \(S\) ranging over **every** avoiding ordered coloring of \(K_{26}\). Both cores were restrictions of the same \(S\), and all 182 crossing edges were free. In every case, avoiding a blue monotone \(C_6\) forces a red alternating \(P_6\), in one of its two orientations, with **at most three crossing edges**.

Define the *width* of a red path as its number of crossing edges. Its successive edge intervals are nested, so its crossing edges form a prefix: width at most three means precisely that its fourth edge is internal. I kept all blue-cycle constraints and forbade only red paths up to the indicated width. Each width-three instance had 4,806 variables and 44,508 clauses. An independent unit-propagation checker verified all four refutations through the empty clause.

| Left labels of \(S\) | Right labels of \(S\) | Width ≤2 | Width ≤3 | Verified proof additions |
|---|---|---:|---:|---:|
| Even | 0–13 | Unresolved | UNSAT | 625,041 |
| Even | 12–25 | SAT | UNSAT | 257,839 |
| Odd | 0–13 | Unresolved | UNSAT | 527,826 |
| Odd | 12–25 | SAT | UNSAT | 430,959 |

Width one was satisfiable in all four cases. For the last-14 joins, the cutoff of three is sharp: independent scans of all 296,010 six-subsets verified models with no blue cycle and no red path of width at most two, but with red paths of width three.

**No counterexample resulted.** This rules out the specified splice for any choice of the common seed, including the published one. It does not rule out unrelated core pairs or establish the conjectured upper bound \(R_{\mathrm{ref}}(P_6^{\mathrm{alt}},C_6^{\mathrm{mon}})\le 27\).
