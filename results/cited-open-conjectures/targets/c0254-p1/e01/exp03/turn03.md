REPORT:

**Every wiring in this five-Petersen-block family admits a 25–25 bisection, with all five blocks individually balanced and all ten links bichromatic.** The hypothesis is ruled out for the entire family, not just the 256 sampled wirings. This does not resolve Conjecture 1.2 for other cubic graphs.

The exact local certificate is a port-color rule. For each of the 75 disjoint edge pairs, I enumerated all \(2^{10}\) colorings, retaining those with five black vertices and at most one same-colored neighbor per vertex. Across all 24 port orders, the same rule held: **a prescribed set of black ports is attainable exactly when it has odd size or consists of the two endpoints of one deleted edge.**

To join the blocks, orient each \(K_5\) link from its black port to its white port. The local rule gives three possible tables per block, one for each pairing of its four ports. Checking all \(2^{10}\) orientations against all \(3^5=243\) choices of tables gave:

| Compatible orientations | Choices of five tables |
|---:|---:|
| 80 | 6 |
| 88 | 105 |
| 92 | 120 |
| 102 | 12 |

Thus every wiring has at least 80 compatible orientations. Each extends to a bisection by choosing a balanced coloring in each block. Since no link is monochromatic, no monochromatic component grows when the blocks are joined.

The unrestricted join, which also allowed unbalanced blocks and compatible monochromatic links, found **54,808 to 84,506** bisections per seeded wiring, counting color reversals separately. Every one of the 256 wirings admitted both an all-block-balanced bisection and one in which opposite block imbalances canceled.
