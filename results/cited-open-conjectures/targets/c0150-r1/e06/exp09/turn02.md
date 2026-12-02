REPORT:
None of the three pairs is a counterexample. Equalizing the original degrees preserves the tie on colorings that use at most two colors on the original vertices, but the full stable specializations differ for every tested path length \(\ell\).

Let \(A\) and \(B\) denote the decorated trees from leaf profiles \((2,2,0,1,1)\) and \((2,0,1,2,1)\), respectively, and write \(S_T=\operatorname{ps}(X_T)\). Each row gives the **first unequal integer coefficient** and two evaluations of the full rational functions modulo \(998244353\). Pairs are in \((A,B)\) order.

| \(\ell\) | Order | First unequal weight \(w\) | \(([q^w]S_A,[q^w]S_B)\) | At \(q=3\) | At \(q=243\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 45 | 18 | (1167251, 1167249) | (497297424, 215025148) | (521076606, 122250342) |
| 2 | 69 | 40 | (190891014, 190861014) | (93432960, 113017255) | (51282194, 741048804) |
| 3 | 93 | 42 | (178369509, 178369507) | (920985003, 491544947) | (796639624, 484175548) |

The integer coefficients count proper colorings by total weight: through weight \(w\), colors \(0,\ldots,w\) suffice exactly. Independently, the full evaluations used the rooted recurrence \(B_T(z)=z\prod_U(S_U-B_U(z))\), \(S_T=L(B_T)\), with \(L(z^j)=(1-q^j)^{-1}\). All denominators were invertible at both points.

The degree-four vertices recover each original core by distance-two adjacency, so the pairs remain nonisomorphic. All \(2^{11}=2048\) assignments of two fixed colors to the original vertices agreed in multiplicity across the 180 bins recording color-class size, internal edge counts of both classes, and attached-path count on the first class. Those data fix the contribution from the subdivision vertices and attached paths. Thus the differences come from **at least three colors on the original vertices**. The hypothesis is ruled out for \(\ell=1,2,3\); this supports, but does not prove, Conjecture 2.11.
