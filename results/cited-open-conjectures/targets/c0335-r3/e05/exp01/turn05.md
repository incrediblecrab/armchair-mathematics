REPORT:
No counterexample. For all 3,059 pairs with \(\Delta\in\{3,4,6\}\) and \(\Delta+1\le n\le1024\), every single pendant-subtree exchange or one-way move that preserved the actual maximum degree either reproduced \(C\) up to isomorphism or **strictly increased** the distance spectral radius.

The swap identity with \(y=D(C)^{16}\mathbf1\) rejected 1,779,659 operation representatives by an exact Rayleigh lower bound. The remaining 1,017 nonisomorphic cases were all two-sided swaps; in every case an exact coordinate-ratio lower bound for \(T\) exceeded the upper bound for \(C\). These counts are operations, not distinct resulting trees.

| Search class | \((n,\Delta)\) | Edit attaining the minimum | Certified interval for \(\rho(T)-\rho(C)\) |
|---|---:|---|---:|
| All moves and swaps | \((1020,3)\) | Move child 1019 from 508 to its sibling 509 | \([0.004471151175,\ 0.004471151176]\) |
| Attachments at unequal depths | \((726,4)\) | Move child 484 from 160 to 241 | \([0.026364011320,\ 0.026364011321]\) |
| Attachments in distinct root branches, at equal depths | \((935,6)\) | Move child 811 from 161 to 186 | \([0.013326553836,\ 0.013326553837]\) |
| Two nonempty subtrees, attachments at unequal depths or in distinct root branches | \((931,6)\) | Exchange child 161 of 31 with child 185 of 36 | \([0.044225792283,\ 0.044225792284]\) |

To rebuild each tree, label \(C\) from \(0\) to \(n-1\), giving each \(v>0\) parent \(\max(0,\lfloor(v-2)/(\Delta-1)\rfloor)\), then apply the listed edit. For the closest rival satisfying the hypothesis’s depth-or-branch restriction, \((935,6)\), the \(m=48\) coordinate ratios give the exact separation
\[
\rho(C)\ \le\ \frac{6668996389888419}{10^{12}}
\ <\ \frac{6669009716442254}{10^{12}}\ \le\ \rho(T).
\]
Thus the single-exchange hypothesis is ruled out throughout the tested range. This favors the conjecture but does not prove it for other rivals or parameters.
