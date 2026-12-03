REPORT:

**No counterexample exists in the specified search range.** The enumeration found 38,968 isomorphism classes of cubic duals at even orders 12–28. Of these, 38,957 were non-vertex-transitive. Every one admitted eight independent sets covering each vertex exactly three times. Thus, for *every* nonnegative vertex weighting of total weight \(W\), those eight sets have total weight \(3W\), so their maximum weight \(A\) satisfies \(8A\ge 3W\). None can give the required strict violation.

The non-vertex-transitive counts by increasing order were \(1,3,9,24,85,312,1355,6243,30925\). Simplicity, cubicity and triangle-freeness were checked directly; the triangulation census matched an independent rooted count at every order. The first coloring search left 15,830 cases unresolved, and SAT supplied verified eight-set certificates for all of them. Exact orbit LPs through order 22 gave \(\chi_f=5/2\) in 410 of 434 non-vertex-transitive cases. The bound \(8/3\) was attained at orders 16 and 24.

**Rebuildable sharp case.** Take the cycle
\(0,6,4,2,3,5,7,9,10,8,12,13,11,1,14,15,0\)
and add the matching \(0\!-\!8,\ 1\!-\!3,\ 2\!-\!15,\ 4\!-\!5,\ 6\!-\!9,\ 7\!-\!11,\ 10\!-\!13,\ 12\!-\!14\).
Exact include-or-exclude recursion gave \(\alpha=6\), so unit weights give \(8A=3W=48\). With bit \(v\) denoting vertex \(v\), the eight independent-set masks are `18969, 18969, 5255, 24932, 7268, 41410, 38040, 41762`. Each vertex occurs exactly three times. Hence \(\chi_f=16/6=8/3\) exactly: equality, not a counterexample.

The weighted-obstruction hypothesis is ruled out for this census. The computation supports, but does not prove, the conjectured extension for all triangle-free subcubic planar graphs.
