REPORT:

**No counterexample exists in the specified two-cap family at depths \(3\) through \(8\).** Every eligible graph admits a \((7:3)\)-coloring. Its seven color classes are independent sets and count each vertex three times, so \(3W\le 7A\) for every nonnegative weight vector, including unrestricted weights on both caps.

| Depth | Repaired plane-map representatives | Eligible ordered cap-label pairs certified |
|---:|---:|---:|
| 3 | 35 | 27,733,739 |
| 4 | 466 | 361,877,090 |
| 5 | 6,428 | 4,973,727,716 |

These counts include interactions between the caps. For each of the **5,363,338,545** eligible pairs, a verified body coloring admitted a hub mask on each rim. For spoke label \(p\), an endpoint-mask overlap \(r\) extends along both private paths exactly when \(3-p\le r\le4-p\); this was checked by exact walk enumeration on the 35 three-element masks.

At depths \(6,7,8\), enumeration covered all \(65,334,1788\) base plane maps, respectively. Every feasible repair had a reversible expansion that preserved both capped rims. Deleting it gives an eligible graph one depth lower. Exact mask enumeration showed that **every** coloring of the retained terminals extends across the deleted gadget, so the depth-five certificate covers all three higher depths.

Separately, unrestricted rational pricing gave matching exact upper and lower bounds on 913 sampled graphs per depth. The sampled maxima rose from \(30/13\) to \(37/16,44/19,51/22,58/25,\) and \(65/28\). The closest had \(W=65,\ A=28\), hence \(3W-7A=-1\), missing the target by \(1/84\) in fractional chromatic number. This rules out the tested hypothesis, not counterexamples to Conjecture 1 outside the family.
