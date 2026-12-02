REPORT:

**No counterexample.** The two-gate cyclic gluing hypothesis is ruled out for both prescribed families at \(k=3\). Deleting the gates certifies all three bridges, but every strongly 3-connected member without a \((3,3)\) vertex retains removable heavy arcs.

| Order | Scope | Removable heavy arcs |
|---|---|---:|
| 23 | All 9,661,856 degree-compatible labelled thinning configurations; 7,256,544 passed all 277 vertex-deletion tests | 21–36; exactly 512 configurations attained 21 |
| 26 | All strongly 3-connected completions with the prescribed degrees, matching arcs and bridges | Exactly 16 of 19; only the three bridges are critical |

**Order 23 minimum.** Take three unreversed copies of the given seed, identify label 0 as gate \(p\) and label 3 as gate \(q\), omit both gate-to-gate arcs, delete \(1_i\to0_i\) in each copy, and retain \(7_i\to8_{i+1}\) cyclically. This gives 87 arcs, 27 heavy. A direct check on this adjacency passed all 277 deletion sets. The six critical heavy arcs are the three bridges, each with separator \(\{p,q\}\), and the three arcs \(1_i\to6_i\), each with separator \(\{7_i,8_i\}\). The other 21 are removable.

**Order 26 exclusion.** With the local matching fixed, there are five entry/exit placements up to relabelling and five gate-incidence types. Across these 25 cases, exact cut enumeration first showed that every intact sector supplies both a \(p\to q\) path and a \(q\to p\) path. Accounting for those paths, none of 530,107 local heavy-arc witness queries survived the degree and connectivity constraints. If the gate arc \(q\to p\) is present, the three sectors themselves supply three internally vertex-disjoint bypasses. Direct checks on 607 distinct full adjacencies agreed: each passed all 352 deletion sets and had exactly 16 removable heavy arcs.

These are family exclusions, not order-wide exclusions. They do not challenge the \(k=2\) theorem or settle the general \(k\ge3\) question.
