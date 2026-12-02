REPORT:

**No counterexample.** Every tested central-edge swap changed the full stable principal specialization. For the proposed path/star bundles and limb masses \(m=3,\ldots,9\), all **15,105** comparisons at orders \(22,24,\ldots,34\) separated at \(q=3\) alone. Exact integer coloring counts separated every one by weight 18.

Write \(S_T=\operatorname{ps}(X_T)\). Conditioning on the root color gives \(B_T(z)=z\prod_U(S_U-B_U(z))\) and \(S_T=L(B_T)\), where \(L(z^j)=(1-q^j)^{-1}\). Joining the two halves subtracts the contribution with equal hub colors. That contribution is identical after swapping \(P,Q\), so the **whole-tree difference** is exactly
\[
\Delta=K(C,P)K(E,Q)-K(C,Q)K(E,P).
\]
I tested this determinant modulo \(998244353\). All specialization denominators were invertible. The last column is the product of \(\Delta(243)^2\) over the ties at \(q=3\); its nonzero value certifies that none survived.

| Swap family | Parameter comparisons | Ties at \(3\) | Product at \(243\) |
|---|---:|---:|---:|
| Fixed path/star bundles, all rooted contexts of orders 1–15 | 9,952,135,903 | 12 | 741550058 |
| Two-limb rerootings, same context pool | 14,968,012,398,112 | 15,125 | 142857586 |
| Singleton rooted paths of orders 1–12, same context pool | 8,568,789,012,483 | 8,637 | 197844360 |
| Equal-half four-block switches, orders 28, 30, 32 combined | 398,284,184 | 0 | 1 |
| Equal-half four-block switches, order 34 | 2,300,501,931 | 1 | 59925031 |
| Equal-half four-block switches, order 36 | 17,345,873,041 | 14 | 597651591 |

The two-limb row covers 1,504 bundle pairs with the same unrooted limb inventory, each limb of order at most six, and no rooted limb in common. The four-block rows use \(|C|=|E|=a,\ |P|=|Q|=b\) for singleton limbs, counting \(a\ge b\ge3\) once by determinant transposition. The rows overlap. Within the path search, all 6,888 comparisons using inequivalent sites of the same tree with isomorphic deletion forests differed by weight 28. The six order-28 comparisons first differed at weight 12 (two pairs) or 14 (four).

**Sharp integer witness for the fixed bundles.** Among all 9,952,135,903 pooled context pairs, the latest first difference was at weight **25**, attained by 63 pairs. One order-44 example has contexts `((((((((()))))(((())(())))))))` and `(((((((((())())()))(()))()))))`, where each parenthesis pair is a vertex enclosing its children. Join their roots. Attach the end-rooted \(P_3\) and center-rooted \(K_{1,3}\) to the first root, and the middle-rooted \(P_3\) and leaf-rooted \(K_{1,3}\) to the second. Before and after swapping bundles, all coefficients through \(q^{24}\) agree, but \([q^{25}]\) is **481,522 versus 481,642**. These are counts from the coloring definition: colors above 25 cannot contribute.

There is also a size-independent restriction for this fixed swap. Let \(\delta d\) be the difference of context-root degrees and \(\delta s\) the difference in numbers of vertices at distance two from those roots, measured before attachment. With \(x=1-q\) and \(n\) the whole-tree order, the first term of \(x^n\Delta\) is \(-\delta d\,x^3/24\) if \(\delta d\ne0\), or \(19\delta s\,x^4/720\) if \(\delta d=0\) but \(\delta s\ne0\). Thus a counterexample from larger contexts would have to match both statistics. The determinant construction is ruled out in the tested ranges; this supports Conjecture 2.11 without proving it or extending the exhaustive all-tree bound.
