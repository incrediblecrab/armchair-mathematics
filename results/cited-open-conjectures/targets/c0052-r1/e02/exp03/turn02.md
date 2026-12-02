REPORT:

No counterexample: all **1,920 rows** tested have only simple negative zeros. This covers all 384 compositions of size 27 in the proposed family and every \(i=2,\ldots,6\). Each row had degree and squarefree degree \(d=13-i\), with Sturm variations \((d,0,0)\) at \((-\infty,0,+\infty)\). None of the 960 last-switch sibling pairs showed a root deficit at either setting.

There is also a shared exact certificate for each \(i\). At the rational points below, **all 384 rows** had the same strictly alternating signs, ending positive at \(0\). Thus every consecutive pair brackets one negative root of every row. The \(d\) intervals account for the full degree.

| \(i\) | \(d\) | Rational evaluation points, in increasing order |
|---:|---:|---|
| 2 | 11 | \(-2048,-128,-24,-7,-3,-2,-1/2,-1/4,-1/8,-1/32,-1/128,0\) |
| 3 | 10 | \(-448,-48,-12,-4,-2,-1,-1/2,-1/4,-1/16,-1/64,0\) |
| 4 | 9 | \(-160,-24,-7,-3,-2,-1/2,-1/4,-1/8,-1/32,0\) |
| 5 | 8 | \(-80,-14,-5,-2,-1,-1/2,-1/8,-1/16,0\) |
| 6 | 7 | \(-44,-9,-3,-2,-1/2,-1/4,-1/16,0\) |

To reproduce the rows, start with \(F=x\) for the lone root, with \(x,y,z\) marking even-outdegree vertices at even and odd levels, and odd-outdegree vertices, respectively. For each multiplicity \(r\), replace \(F\) by \([u^r]F(X,Y,Z)\), where \(X=x+uYZ,\ Y=y+uXZ,\ Z=z+uXY\). This counts the maximal-label forest appended at each old vertex: each new child flips its parent’s outdegree parity and starts at the opposite level. The coefficient of \(t^j\) in row \(i\) is then the sum of coefficients of \(x^a y^b z^c\) with \(\lfloor a/2\rfloor=i\) and \(\lfloor b/2\rfloor=j\).

The separated-switch hypothesis is ruled out for these parameters. In fact, the shared signs certify simple negative zeros even for every convex combination of the tested rows at fixed \(i\). This supports the conjecture but does not settle it for other multiplicities or row indices.
