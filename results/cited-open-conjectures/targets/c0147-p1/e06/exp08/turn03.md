REPORT:

No counterexample was found in 30 distinct source–target–\(k\) cases. For the prioritized \(k=2\) seed, moving the box changed the first nonzero coefficient from \(+1\) at degree 5 to \(+4\) at degree 4. The cancellation weakened rather than changing sign.

For \(\lambda=(15,12,9,4,4,3,1,1)\), the exact normalized Schur coefficients were:

| Source \(\mu\) | Dominance interval size | Nonzero degrees | First terms |
|---|---:|---|---|
| \((16,14,6,6,4,2,1)\), control | 120 | \(5\)–\(444\) | \(q^5+52q^6+1363q^7+24032q^8\) |
| \((16,14,7,5,4,2,1)\), moved | 200 | \(4\)–\(444\) | \(4q^4+206q^5+5362q^6+94081q^7\) |

I computed \([m_\nu]P_\mu\) by horizontal-strip branching, solved the ordinary SSYT Kostka system in descending dominance order, and multiplied by \(\prod_{c\in\mu}[\operatorname{arm}(c)+k(\operatorname{leg}(c)+1)]_q\). A separate Schur alternant extraction gave the moved seed’s degree-4 coefficient as \(335564128-335564124=4\). All degrees through 224 were checked directly; reciprocity gives the other half. The resulting polynomial also matched a direct rational evaluation at \(q=2\).

The six-row extensions showed a consistent order effect. At \(k=3\), splicing the two-row family first and the balanced-rectangle family second gave leading term \(2q^{r+m-1}\) for every \(3\le r,m\le5\); reversing the order gave \(q^{r+m-1}\) throughout the same grid. Each moved interval had exactly two possible first-three-row totals, as predicted. The closest cancellation was at \(r=m=5\) in reverse order: for \(\mu=(26,21,17,15,14)\) and \(\lambda=(21,21,21,15,10,5)\), the degree-9 coefficient was exactly \(1273641799247482-1273641799247481=1\).

Across all 30 cases, every polynomial was positive throughout its support and weakly increasing to its midpoint. The one-box move across the cut looks unpromising as a counterexample mechanism in these families; the computations favor, but do not prove, Haglund’s conjecture.
