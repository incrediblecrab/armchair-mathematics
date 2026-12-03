REPORT:
**No counterexample: both dodecahedral scaffolds pass for every independent choice of cap, junction orientation, and marking at depth one.** Each unmarked geometry admits a **proper** 4-coloring in which every vertex sees all three other colors. This certifies every marking at once: each triangle is rainbow, so a guard can take its missing fourth color. The guard sees three colors, and no existing vertex loses a neighbor color.

| Scaffold | Distinguished-port vectors | Certified by cap-mask substitution | Certified by a separate exact join |
|---|---:|---:|---:|
| Vertex deleted, 9 pentagons | 1,953,125 | 1,953,125 | 0 |
| Three-edge star slit, 12 pentagons | 244,140,625 | 244,140,533 | 92 |

The substitution test used proper five-port words with three colors. Each such word has one color occurring just once. When that position differs from the junction’s distinguished port, the junction has an internally satisfied extension whose five neighbor-color masks contain the corresponding cap masks **at each port**. Allowing the missing fourth color to vary by face gave 384 distinct usable singleton-position vectors on the deleted scaffold and 654 on the slit. Every mixed cap/junction geometry had a passing substitution: none of the 92 exceptions persisted for all five declarations at a cap position.

For the 92 remaining all-junction geometries, the larger all-rainbow table had 168 labeled junction rows, each retaining the boundary word, five actual masks, and a realizing interior assignment. **All 92 joins succeeded.** For each witness I kept the three split-center copies distinct, reconstructed the graph, and checked that every joined mask equaled the mask computed directly from the vertex’s open neighborhood.

This excludes the proposed depth-one family as a source of counterexamples to Conjecture 1.4; it does not settle the conjecture in general.
