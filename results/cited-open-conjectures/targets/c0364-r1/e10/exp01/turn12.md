REPORT:

**The hypothesis holds.** Every screened rank-eight boundary admitting delayed rows \((4,5)\) or \((5,6)\) in the stated common-leading-pair regime has at least four LR tableaux in its **full** fiber. The computation has no width cutoff. It rules out a counterexample in these two classes, not in rank eight generally.

| Flag \((p,q,r)\) | Height-zero boundary generators | Height-one boundary generators | Coverage nodes | Unresolved leaves |
|---|---:|---:|---:|---:|
| \((4,5,6)\) | 144 | 33 | 303,897 | 0 |
| \((4,5,7)\) | 165 | 242 | 97,384 | 0 |
| \((4,5,8)\) | 166 | 65 | 19,487 | 0 |
| \((5,6,7)\) | 165 | 21 | 1,896,079 | 0 |
| \((5,6,8)\) | 166 | 64 | 79,704 | 0 |

**Why the coverage is exhaustive.** Integral completion gives every flagged boundary as one height-one generator plus a nonnegative integral sum of height-zero directions. Reversing the order of the skew-column inequalities produced identical array generators. Across the five flags there were 424 distinct height-one boundaries *before screening*; exactly 42 had coefficient three. None of those 42 passed both the Horn-strict and gap-cost screens.

For each generator, the coverage calculation branched on an unmet screen: any screened extension must use a direction that makes the corresponding Horn slack positive or opens a required gap. Repeating a direction cannot help satisfy either strict-positivity test. Once a partial sum had four tableaux, adding an integral LR array injected all four into every extension. The replay used all 8,499 proper coefficient-one Horn inequalities and 1,839 gap-support clauses; it counted ordinary rank-eight tableaux exactly, without restricting them to the flag. Turn 6 retains the lossless projected generators, and Turn 11 gives the deterministic coverage replay for all five flags.

**Why counting the full fiber matters.** For
\[
\lambda=(5,5,5,3,1,1,0,0),\quad
\mu=(5,5,5,5,3,2,1,0),\quad
\nu=(9,9,8,7,5,5,2,1),
\]
there is **one** tableau of flag \((5,6,7)\), but \(c^\nu_{\lambda,\mu}=9\): six tableaux have flag \((4,5,6)\), two have \((4,5,7)\), and one has \((5,6,7)\). Direct LR-word enumeration and an independent horizontal-strip count agree. Nine is an attained count, not a claimed universal minimum.
