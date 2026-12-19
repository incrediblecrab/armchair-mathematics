REPORT:

**No counterexample: all 210,095,376 tested three-edge joins admit a \((1,1,2,3)\)-packing colouring.** This exhausts the proposed family, not the general question.

The 621 connected simple cubic bases through order 14, plus the specified 16-vertex rim and 30-vertex pentagon example, yielded 8,368 connected vertex-deleted lobes. I tested all six port matchings for each of the 35,015,896 unordered lobe pairs, including self-pairs. These counts are matching choices, not distinct graphs up to isomorphism.

| Restriction on the six ports | Joins admitting a colouring |
|---|---:|
| Only the two independent colours | 207,466,558 |
| No port uses the 3-packing colour | 210,094,836 |
| At most one port per lobe uses the 3-packing colour | **210,095,376** |

For each ordered port-colour triple, I computed the maximal realizable profiles of capped distances to the packing colours, checking each witness against shortest-path distances in its lobe. Larger distances can only improve compatibility. At every matched pair, a fitting profile pair satisfies \(d_L+1+d_R>s_c\) for each colour \(c\), ruling out conflicts across one cut edge. A conflict using two cut edges would have length three and require two ports of the same lobe to carry the 3-packing colour. The final row rules that out for every witness.

The 540 joins that **require** a 3-packing port show why the weaker tests could suggest a false obstruction. One is the triangular prism: take triangles \(012\) and \(345\) and add \(03,14,25\). Without the 3-packing colour, each triangle would need a 2-packing vertex, but the prism has diameter two. Nevertheless, `301210` in vertex order \(0,\ldots,5\) is a valid colouring: both independent classes have minimum distance two, and each higher packing is a singleton. The incompatibility hypothesis is therefore ruled out for the tested bases; the computation does not settle it for larger lobes.
