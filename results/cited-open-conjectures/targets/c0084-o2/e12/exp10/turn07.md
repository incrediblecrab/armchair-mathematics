REPORT:

**No counterexample in either search.** In both families, the computation gave a stronger result than lookup: every tested zero-defect source \(x\) had **no** positive-defect vertex in \([x,w]\). Thus no upward neighbor was needed to detect one.

**Three runs, \((3,3,\infty)\).** For \(w=(ac)^i b(ca)^j b(ac)^k\), this holds for all \(i,j,k\ge1\) and every source of corank at most 12. The symbolic deletion computation certified 392 parameter regions for \(j\ge2\), plus 64 for \(j=1\), where the displayed word shortens by two letters. On the entire orthant \(i\ge8,\ j\ge8,\ k\ge7\), the exact counts per top were:

| Source corank | Vertices | Positive defect | Zero with a positive above |
|---:|---:|---:|---:|
| 8 | 308 | 34 | 0 |
| 9 | 384 | 42 | 0 |
| 10 | 468 | 50 | 0 |
| 11 | 560 | 58 | 0 |
| 12 | 660 | 66 | 0 |

This is not extrapolation from small parameters. In amalgam normal form, deleting a letter \(p\) positions from the nearer end of an alternating run lowers length by at least \(2p+1\). That bounds the deletions relevant to corank 12. On each region, the computation certified that distinct normal forms stayed distinct, counted all upward reflection neighbors to obtain \(q_w(x)=\#\mathrm{up}(x)-(\ell(w)-\ell(x))\), and propagated positive reachability separately along covers.

**Single middle, \((3,6,\infty)\).** For \(w=L(ca)^nR\), the exclusion covers **all coranks, all \(n\ge1\), and all 72 cap pairs**. For \(n\ge4\), the two layers nearest the top of the middle run were kept separate; all remaining non-base layers have the same defect by type. Each additional such layer contributes exactly two upward neighbors and two units of corank to a non-base vertex below it. Base defects instead have slope 0 or 2, with positive support fixed by \(n=4\). Among all **44,304 directed edge types** in this unbounded case, none goes from zero to positive. Across the 72 tops, counting vertices separately per top, there are exactly \(2016n+820\) vertices and \(608n-18\) positives for every \(n\ge2\); at \(n=1\) the counts are 2,838 and 578.

These families are therefore ruled out as counterexample sources within the stated scopes. The computations support the corrected assertion but do not decide it in general; in particular, three-run coranks above 12 remain open.
