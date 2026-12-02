REPORT:

**The cap-preservation hypothesis holds through order 17.** I tested all 91,729 nonisomorphic arms, one internal edge per automorphism orbit fixing the old port, with both exact caps. None of the 4,088,194 capped cases lost both guarantees.

With a black external parent, the exact counts by new-root color at arm weight \(D=-1\) were:

| Cap at old port | White root only | Black root only | Both colors | Neither |
|---|---:|---:|---:|---:|
| L | 17,203 | 18 | 2,026,876 | 0 |
| R | 22 | 0 | 2,044,075 | 0 |

For each of the 8,159,145 positive entries counted by root color, I checked a coloring on the expanded arm: its weight was exactly \(-1\), and every vertex had at most one same-color neighbor, counting the parent edge at the root. The black-root test mattered: a white-root-only search would have missed 18 L-cap cases. Reversing a black-root witness while keeping the parent black gives the required opposite-root witness at \(+1\).

Together with the supplied smaller-arm census and binary-join rule, this covers every order-23 arm obtained by subdividing an edge of a connected simple order-22 cubic graph with a bridge. No arm failed the guarantee test, so there was no candidate for hub-triple verification. This route yields no counterexample; it does not settle Conjecture 1.2 in general.
