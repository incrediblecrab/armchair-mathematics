REPORT:

No counterexample exists at \(n=31\), \(10\le c\le27\), with minimum selected witness-mask size exactly three. Every such family has at most \(2^c\) members. **No case reached the three-additional-anchor test**, so its pruning power was not measured.

Of the **2,277,311 affine classes**, the levelwise weight bound closed 2,273,688 for this minimum-mask case. Verified binary bases on every translate of \(B\) established the full optimum \(2^c\) for another 3,611 classes. The remaining 12 classes had **587** realized three-witness anchors up to symmetry. For each anchor \(R\), the exact count of holes \(H\) satisfying both \(|W(H)|\ge3\) and \(W(H)\cap R\ne\varnothing\) was already below \(2^c\), before requiring those holes to be mutually compatible.

The closest case by proportion was \(c=25\), with \(C\) encoded by the integer `1876361083` (bit \(i\) denotes residue \(i\)). Its heaviest anchor neighborhood contained **32,601,315** holes, **953,117 below** \(2^{25}=33,554,432\). This rules out the three-witness route in the tested range and favors equality there; it does not settle families with minimum mask size at least four outside the basis-certified classes.
