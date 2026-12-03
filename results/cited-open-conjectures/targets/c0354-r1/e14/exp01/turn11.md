REPORT:
**No counterexample at \((23,2,2)\).** The exact maximum is \(1,224,392\) sets, so \(w(23,2,2)=153,049/1,048,576\). Both proposed products attain it. The computation proves equality by a **conditional cover**; the best single cover tried still had 2,378 units uncovered.

The exclusive-side conflict flow saturated all **356,664** units on each side, using 354,973 positive profile arcs. Thus no Hall-deficient exchange exists between the two products. The upper bound for families using outsiders required a separate step.

For each of the 1,976,968 self-compatible profiles, use ID \(9z+3u+v\), the stated binomial weight, and the prefix conflict test from the research log. After building a partial cover of cost \(P=1,224,392\), suppose a family larger than \(P\) contains profile \(x\). Let \(R(x)\) be the uncovered weight of still-possible profiles compatible with \(x\). Let \(L(x)\) be the cost of groups whose every still-possible member conflicts with \(x\). The family has size at most \(P-L(x)+R(x)\): it can take at most one profile per group and none from the lost groups. Hence **\(R(x)\le L(x)\) rules out \(x\) from any family larger than \(P\)**, without ruling it out from a tie.

| Cover round | Groups | Within-group conflict checks | Initial uncovered weight | Elimination passes |
|---|---:|---:|---:|---:|
| 1 | 1,145,374 | 3,269,991 | 14,317 | 7 |
| 2 | 874,390 | 681,647 | 673 | 3 |

To rebuild the covers, sort anchors in \(A\) by increasing conflicting weight outside \(A\), then conflicting profile count outside \(A\), then ID. Try \(B\setminus A\) first, ordered by conflicting weight in \(A\); order the other outsiders by total conflicting weight, breaking ties by ID. Greedily append positive-residual profiles conflicting with every group member, then charge the minimum remaining weight. Apply exclusions simultaneously after each pass. In round 2 omit excluded outsiders and prioritize previously uncovered profiles within each outsider class. The last three passes reduced the uncovered weight from **673 to 673 to 218 to 0**. Exactly the 703,200 profiles of \(A\) survived, of total weight \(P\). Certificate transcript SHA-256: `87b3bd16de0791d1198da3753b66aefbe350fdbffd9e2d2f31777b7fd459602a`.

This also gives the exact maximum **612,196** at \((22,2,2)\): a larger family would exceed the certified 23-point bound after adjoining a free coordinate, and the \(10+12\) product attains 612,196. These two cases favor product optimality; they do not settle the general conjecture.
