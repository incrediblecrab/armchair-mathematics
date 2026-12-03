REPORT:

**No counterexample among the 490 eligible joins.** At heights \(h=3,4,5\), every tested \(T=B_h(s)\!-\!B_h(t)\) had \(\rho(C)<\rho(T)\) for the packed complete tree \(C\) of the same order and maximum degree three. None was isomorphic to \(C\), and no comparison was unresolved.

| \(h\) | Joins tested | Closest \((s,t)\) | \(n\) | Exact enclosure of the smallest \(\rho(T)-\rho(C)\) | Separator \(\rho(C)<q<\rho(T)\) |
|---:|---:|---:|---:|---:|---:|
| 3 | 22 | \((4,7)\) | 52 | \([0.59894570,\,0.59894571]\) | \(303\) |
| 4 | 92 | \((15,15)\) | 122 | \([0.51801802,\,0.51801803]\) | \(4832/5\) |
| 5 | 376 | \((31,31)\) | 250 | \([0.32106755,\,0.32106756]\) | \(2453\) |

Each comparison used the paper’s distance matrix directly: with \(x=D^{48}\mathbf1\), the minimum and maximum of \((Dx)_v/x_v\) give exact rational bounds \(L\) and \(U\). Every join satisfied \(U(C)<L(T)\). The decimal endpoints above are outward-rounded rationals, and each listed closest split was certified unique at its height.

**Balancing sometimes helps, but never enough to beat \(C\) here.** Across all 1,585 same-height, same-order pairs of eligible splits, the more balanced split had smaller radius in 250 and larger radius in 1,335. For example, at \(h=3,\ n=44\),
\[
\rho(C)<\rho(T_{3,4})<1202/5<\rho(T_{2,5}),
\qquad T_{s,t}=B_3(s)\!-\!B_3(t).
\]
Thus the proposed mechanism is real but not monotone. The smallest penalty decreased with height, yet remained strictly positive throughout the tested range. This favors the conjecture without settling larger heights or other trees.
