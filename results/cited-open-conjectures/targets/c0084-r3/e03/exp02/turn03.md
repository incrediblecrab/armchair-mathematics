REPORT:
**No counterexample occurs in the proposed \(F_4\) seven-vertex \(B_2\) slices.** Both forced positive neighbors lost a shared right descent at 52 distinct endpoint pairs \((x,w)\). At every one of those pairs, **at least two other positive upward reflection neighbors retained all shared descents**, and at least one of them was a Bruhat cover.

The 72 unordered reflection pairs with product of order four generated 18 distinct \(B_2\) subgroups. The standard subgroup gave no seven-vertex slice; the other 17 gave 1,584 intersections \((H,Hx,w)\) of size seven. Among their intrinsic-rank-one bottoms, 352 had \(d_w(x)=\ell(w)\), representing 168 distinct endpoint pairs. Testing \(C=D_R(x)\cap D_R(w)\) gave:

| Forced neighbors retaining \(C\) | Eligible slice-bottom incidences |
|---:|---:|
| 0 | 56 |
| 1 | 228 |
| 2 | 68 |

The 56 doubly blocked incidences account for the 52 pairs above. Across those pairs, the number of **other** positive neighbors retaining \(C\) was \(2,3,4,5,6\) at respectively \(6,22,4,4,16\) pairs. Degrees counted all 24 literal left reflection images **before** filtering by descents. Bruhat membership was computed both by the subword recurrence and by closure under lower covers.

**Example attaining the minimum of two.** Write digits for simple generators in the chain \(1\!-\!2\!\stackrel{4}{-}\!3\!-\!4\), with words multiplied left to right. Take
\[
w=12132132432132343213234,\qquad x=23234321324.
\]
Here \(D_R(x)=D_R(w)=C=\{1,2,4\}\) and \(d_w(x)=\ell(w)=23\). The slice subgroup has reflection words \(323,\ 1234321,\ 3213234321323,\ 123214321324321\). Its two forced neighbors, given by left labels \(1234321\) and \(3213234321323\), both have degree 24, but their right descent sets are respectively \(\{1,2\}\) and \(\{1,4\}\). The **complete** list of upward neighbors \(tx\le w\) in \(M_C\) is:

| Left reflection \(t\) | \(tx\) | \(d_w(tx)\) |
|---|---|---:|
| `1` | `123234321324` | 23 |
| `12321` | `1213213234321324` | 24 |
| `13213` | `321324321324` | 24 |

Thus even when the parabolic filter removes both slice witnesses, it leaves a defect-one long edge and a defect-one cover in this example. Since every admissible \(J\) is contained in \(C\), shrinking \(J\) cannot remove a surviving detector. This rules out the proposed mechanism, not a counterexample outside the tested family.
