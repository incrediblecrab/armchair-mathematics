REPORT:
No nonempty planar all-even mask exists in any of the three grids. Thus **no singleton lift of any tested mask is a counterexample**, for arbitrary real heights.

| Grid | Nonempty even-sized masks | Passed both coordinate normals | Passed all planar secant normals as well |
|---|---:|---:|---:|
| \(4\times4\) | 32,767 | 21,327 | 0 |
| \(4\times5\) | 524,287 | 105,495 | 0 |
| \(5\times5\) | 16,777,215 | 522,975 | 0 |

The enumeration counted distinct integer dot products exactly. Secant normals suffice: at every other planar normal all dot products are distinct, so the count is the mask size. Every odd planar count persists under every singleton lift because \((x,y,h)\cdot(u,v,0)=xu+yv\), independently of \(h\).

The hypothesis is exhausted on these grids: no mask reached the height-solving stage. Question 1.1 remains unresolved in general.
