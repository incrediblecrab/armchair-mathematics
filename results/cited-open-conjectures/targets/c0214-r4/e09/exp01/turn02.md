REPORT:

No counterexample: **every connected core of exact outer width 11 or 12 retaining the top-right cell has \(H_C(x)>0\) throughout \(0<x<1\).** Thus no northeast ribbon attachment to any of these cores, of any length, has negative slope.

| Outer width | Connected cores tested | Cores with a negative Bernstein coefficient | Minimum \(H_C(1/2)\) | Cores attaining minimum |
|---:|---:|---:|---:|---:|
| 11 | 394,404 | 0 | \(1/1024\) | 352,716 |
| 12 | 1,494,240 | 0 | \(1/2048\) | 1,352,078 |

The sign test was exact, not a grid search. For \(n=|C|\), the computation formed the integer coefficients \(B_i\) in \(H_C(x)=\sum_{i=0}^{n-1}B_i x^i(1-x)^{n-1-i}\). In every connected case, all \(B_i\ge0\) and at least one \(B_i>0\). Since every basis function is positive in the open interval, no root isolation was needed. As a check, integrating the two full-staircase densities recovered the exact slopes \(256/969969\) and \(256/2028117\), respectively.

The negative-tip-density hypothesis is **ruled out at both widths**. This supports the conjecture but does not settle it at arbitrary width.
