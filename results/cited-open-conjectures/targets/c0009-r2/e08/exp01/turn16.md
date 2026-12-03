REPORT:

**No \(K_{28}\) avoider exists.** The exact computation gives \(R_{\mathrm{ref}}(P_9^{\mathrm{alt}},C_4^{\mathrm{mon}})=28\), as Conjecture 4.7 predicts for \((a,b)=(9,4)\). This settles that pair only.

**Lower bound.** The supplied \(K_{27}\) red-row masks give 204 blue edges. Direct enumeration found **0** red alternating paths in each orientation on all 4,686,825 nine-subsets and **0** blue perimeters on all 17,550 quadruples.

**Upper bound.** Summing the interval-rank increments gives at most \(\sum_{j=0}^{27}\min(j,7)=168\) red edges, hence at least 210 blue edges. Avoiding a blue perimeter forces all common blue neighbors of a pair onto one circular arc. This lets the blue edges be oriented so every blue triangle is cyclic; each in- or out-neighborhood is therefore a red clique of size at most eight. Thus the maximum blue degree is at most 16. If it is at most 15, the edge count forces 15-regularity. Otherwise there is a degree-16 vertex with eight in-neighbors and eight out-neighbors.

The 15-regular case was refuted in **4,558 checked RUP additions**. The degree-16 case reduced to **107** ordered neighborhood templates after accounting for reversal. Two independent computations reproduced the same template table, and every template was refuted with all order-preserving placements of the remaining 11 vertices allowed. These refutations took **3,693,865 checked RUP additions**. They did not assume any path-prefix colors, so they cover all eight first-blue-edge branches of \((0,27,1,26,2,25,3,24,4)\).

The turn-15 replay script regenerates the 108 checked refutations and eight branch indexes. Proof-manifest SHA-256: `5551687ed44e51618df1ec88aae9d13723fad9b33bccf809343286bcbf1e1249`.
