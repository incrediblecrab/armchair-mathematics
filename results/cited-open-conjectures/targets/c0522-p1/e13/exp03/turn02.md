REPORT:
None of the 12 main classes of order-six Latin squares gives a counterexample. Every complement \(G\) has minimum degree \(20\) and is 9-extendable, but **deleting any of its 360 edges preserves 9-extendability**. Thus every candidate fails minimality.

The exact search partitioned all 9,408 reduced squares into the 12 main classes and tested every vertex pair in one representative per class, without assuming edge transitivity.

| Test | Root pairs | Rooted candidate sets \(L\) tested | Tutte obstructions |
|---|---:|---:|---:|
| Original \(G\), rooted at an \(H\)-edge | 3,240 | 686,880 | 0 |
| Deletion \(G-xy\), rooted at the deleted edge | 4,320 | 138,240 | 0 |

The test certifies the stronger result that **every 18-set has a perfect matching, before and after each deletion**. If an 18-set failed in \(G\), a Tutte barrier \(T\) would leave at least \(|T|+2\) odd components; vertices from two distinct odd components give an \(H\)-edge root. If an 18-set first failed after deleting \(xy\), restoring \(xy\) would have to merge two odd components, so \(x,y\) themselves give the root. The search found no qualifying \(L=S\setminus T\) in either case. Hence every 9-matching leaves 18 vertices that can be matched.

This rules out the entire proposed Latin-square family, not the conjecture.
