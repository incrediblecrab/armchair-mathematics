REPORT:

**No counterexample: the optimal pentagon deficit is exactly \(D=0\) for all 35 fullerenes on 20–36 vertices.** The isomer counts at even orders \(20,22,\ldots,36\) were \(1,0,1,1,2,3,6,6,15\), matching the fullerene census.

For each graph, I weighted every vertex by the number of pentagons containing it. Exact maximum-weight independent-set computation returned **24 in every case**. This certifies simultaneous saturation: each of the twelve pentagons contributes at most two, so the returned set takes exactly two vertices from every pentagon. For example, on the 36-vertex spiral `55656665556555566565`, the saturating set has bitmask `0x954a10894` in the generator’s zero-based triangle order.

The same set therefore certifies \(\alpha_w=2\) for **every** normalized choice of pentagon coefficients on its graph, while \(w(V)=5\). The counterexample test would require \(8\alpha_w<3w(V)\); instead it gives \(16>15\). No LP was needed. This rules out the pentagon-cluster hypothesis throughout the tested range, but does not rule out an obstruction from other vertex weights or settle the fractional conjecture.
