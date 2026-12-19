REPORT:
No counterexample. The exact computation found only one rooted state: **the pendant edge can be ordinary, or it can be strong with zero other strong colors incident at its root**. This rules out the nested-bridge hypothesis for every finite bridge tree over the specified cores, at any depth.

I tested 3,150 bridgeless core types plus the singleton hub. The 128 one-socket cores all realized that state. Attaching children in that state and testing every root choice gave 10,014 transitions: 128, 1,734, 1,416, and 6,736 for cores with one through four sockets, respectively. Every transition returned the same state. Each SAT coloring was checked directly against the matching and induced-matching definitions.

The sole state pairs with itself in both ways. For an ordinary bridge, each side has at most two incident strong colors, so the two sets can be renamed disjointly. For a strong bridge, both sides can use the same bridge color with only ordinary colors on their other root edges. Thus **any chosen bridge** in the family can receive any of the six colors.

The smallest witness has five vertices before adding the pendant. Its root is `4`; its edges in order, including the temporary pendant `45`, are `02 03 04 12 13 14 23 45`. With `0,1` ordinary, the color words are `20113540` for an ordinary pendant and `51030142` for a strong pendant. In the latter, `04` and `14` receive `0` and `1`, certifying the exact minimum of zero.

This rules out one obstruction to the \((1^2,2^4)\) conjecture, not all obstructions. The separate cubic \((1,2^7)\) question is answered affirmatively by the cited Liu–Santana–Short theorem.
